import Magnets.Tiny.Link

/-! # Intermediate values for the two-block certificate

Each row gives the four valence bond columns in lexicographic order.
Zero rows are suppressed. The following modules check each entry.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

def off : Two → ℤ := fun _ => 0
def quad (a b c d : ℤ) : Two → ℤ := fun i => if i.1 then if i.2 then d else c else if i.2 then b else a

def oneV : Table Eight Two := fun u =>
  if u.1.1.1 then
    if u.1.1.2 then
      if u.1.2.1 then
        if u.1.2.2 then off
        else
          if u.2.1.1 then
            if u.2.1.2 then off
            else if u.2.2.1 then off else if u.2.2.2 then off else quad 0 16 16 0
          else
            if u.2.1.2 then if u.2.2.1 then off else if u.2.2.2 then off else quad 0 16 (-16) 0
            else
              if u.2.2.1 then if u.2.2.2 then off else quad 0 (-16) 16 0
              else if u.2.2.2 then quad 0 (-16) (-16) 0 else off
      else
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then off
            else
              if u.2.2.1 then off else if u.2.2.2 then off else quad 0 (-16) (-16) (-32)
          else
            if u.2.1.2 then if u.2.2.1 then off else if u.2.2.2 then off else quad 0 (-16) 16 0
            else
              if u.2.2.1 then if u.2.2.2 then off else quad 0 16 16 32
              else if u.2.2.2 then quad 0 16 (-16) 0 else off
        else
          if u.2.1.1 then
            if u.2.1.2 then if u.2.2.1 then off else if u.2.2.2 then off else quad 0 0 0 16
            else
              if u.2.2.1 then if u.2.2.2 then off else quad 0 0 (-16) 0
              else if u.2.2.2 then quad 0 0 16 16 else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad 0 0 (-16) (-16)
              else if u.2.2.2 then quad 0 0 16 0 else off
            else if u.2.2.1 then if u.2.2.2 then quad 0 0 0 (-16) else off else off
    else
      if u.1.2.1 then
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then off
            else
              if u.2.2.1 then off else if u.2.2.2 then off else quad (-32) (-16) (-16) 0
          else
            if u.2.1.2 then if u.2.2.1 then off else if u.2.2.2 then off else quad 32 16 16 0
            else
              if u.2.2.1 then if u.2.2.2 then off else quad 0 16 (-16) 0
              else if u.2.2.2 then quad 0 (-16) 16 0 else off
        else
          if u.2.1.1 then
            if u.2.1.2 then if u.2.2.1 then off else if u.2.2.2 then off else quad 0 (-16) 0 0
            else
              if u.2.2.1 then if u.2.2.2 then off else quad 16 0 0 0
              else if u.2.2.2 then quad 16 16 0 0 else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad (-16) (-16) 0 0
              else if u.2.2.2 then quad (-16) 0 0 0 else off
            else if u.2.2.1 then if u.2.2.2 then quad 0 16 0 0 else off else off
      else
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then if u.2.2.1 then off else if u.2.2.2 then off else quad 0 16 0 16
            else
              if u.2.2.1 then if u.2.2.2 then off else quad 16 0 16 0
              else if u.2.2.2 then quad 16 16 16 16 else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad (-16) (-16) (-16) (-16)
              else if u.2.2.2 then quad (-16) 0 (-16) 0 else off
            else
              if u.2.2.1 then if u.2.2.2 then quad 0 (-16) 0 (-16) else off else off
        else
          if u.2.1.1 then
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad 0 16 16 0
              else if u.2.2.2 then quad 0 (-16) (-16) (-32) else off
            else
              if u.2.2.1 then if u.2.2.2 then quad (-32) (-16) (-16) 0 else off else off
          else
            if u.2.1.2 then if u.2.2.1 then if u.2.2.2 then quad 32 16 16 32 else off else off
            else off
  else
    if u.1.1.2 then
      if u.1.2.1 then
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then off
            else if u.2.2.1 then off else if u.2.2.2 then off else quad 32 16 16 32
          else
            if u.2.1.2 then
              if u.2.2.1 then off else if u.2.2.2 then off else quad (-32) (-16) (-16) 0
            else
              if u.2.2.1 then if u.2.2.2 then off else quad 0 (-16) (-16) (-32)
              else if u.2.2.2 then quad 0 16 16 0 else off
        else
          if u.2.1.1 then
            if u.2.1.2 then
              if u.2.2.1 then off else if u.2.2.2 then off else quad 0 (-16) 0 (-16)
            else
              if u.2.2.1 then if u.2.2.2 then off else quad (-16) 0 (-16) 0
              else if u.2.2.2 then quad (-16) (-16) (-16) (-16) else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad 16 16 16 16
              else if u.2.2.2 then quad 16 0 16 0 else off
            else if u.2.2.1 then if u.2.2.2 then quad 0 16 0 16 else off else off
      else
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then if u.2.2.1 then off else if u.2.2.2 then off else quad 0 16 0 0
            else
              if u.2.2.1 then if u.2.2.2 then off else quad (-16) 0 0 0
              else if u.2.2.2 then quad (-16) (-16) 0 0 else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad 16 16 0 0
              else if u.2.2.2 then quad 16 0 0 0 else off
            else if u.2.2.1 then if u.2.2.2 then quad 0 (-16) 0 0 else off else off
        else
          if u.2.1.1 then
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad 0 (-16) 16 0
              else if u.2.2.2 then quad 0 16 (-16) 0 else off
            else if u.2.2.1 then if u.2.2.2 then quad 32 16 16 0 else off else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then quad (-32) (-16) (-16) 0 else off else off
            else off
    else
      if u.1.2.1 then
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then if u.2.2.1 then off else if u.2.2.2 then off else quad 0 0 0 (-16)
            else
              if u.2.2.1 then if u.2.2.2 then off else quad 0 0 16 0
              else if u.2.2.2 then quad 0 0 (-16) (-16) else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad 0 0 16 16
              else if u.2.2.2 then quad 0 0 (-16) 0 else off
            else if u.2.2.1 then if u.2.2.2 then quad 0 0 0 16 else off else off
        else
          if u.2.1.1 then
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad 0 16 (-16) 0
              else if u.2.2.2 then quad 0 16 16 32 else off
            else if u.2.2.1 then if u.2.2.2 then quad 0 (-16) 16 0 else off else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then quad 0 (-16) (-16) (-32) else off else off
            else off
      else
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad 0 (-16) (-16) 0
              else if u.2.2.2 then quad 0 (-16) 16 0 else off
            else if u.2.2.1 then if u.2.2.2 then quad 0 16 (-16) 0 else off else off
          else
            if u.2.1.2 then if u.2.2.1 then if u.2.2.2 then quad 0 16 16 0 else off else off
            else off
        else off

def oneW : Table Eight Two := fun u =>
  if u.1.1.1 then
    if u.1.1.2 then
      if u.1.2.1 then
        if u.1.2.2 then off
        else
          if u.2.1.1 then
            if u.2.1.2 then off
            else if u.2.2.1 then off else if u.2.2.2 then off else quad 0 (-8) (-8) 0
          else
            if u.2.1.2 then if u.2.2.1 then off else if u.2.2.2 then off else quad 0 8 8 16
            else
              if u.2.2.1 then if u.2.2.2 then off else quad 16 8 8 0
              else if u.2.2.2 then quad (-16) (-8) (-8) (-16) else off
      else
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then off
            else if u.2.2.1 then off else if u.2.2.2 then off else quad 0 8 8 16
          else
            if u.2.1.2 then if u.2.2.1 then off else if u.2.2.2 then off else quad 0 (-8) (-8) 0
            else
              if u.2.2.1 then if u.2.2.2 then off else quad (-16) (-8) (-8) (-16)
              else if u.2.2.2 then quad 16 8 8 0 else off
        else
          if u.2.1.1 then
            if u.2.1.2 then if u.2.2.1 then off else if u.2.2.2 then off else quad 0 0 0 (-16)
            else off
          else
            if u.2.1.2 then off
            else if u.2.2.1 then if u.2.2.2 then quad 0 0 0 16 else off else off
    else
      if u.1.2.1 then
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then off
            else if u.2.2.1 then off else if u.2.2.2 then off else quad 16 8 8 0
          else
            if u.2.1.2 then
              if u.2.2.1 then off else if u.2.2.2 then off else quad (-16) (-8) (-8) (-16)
            else
              if u.2.2.1 then if u.2.2.2 then off else quad 0 (-8) (-8) 0
              else if u.2.2.2 then quad 0 8 8 16 else off
        else
          if u.2.1.1 then
            if u.2.1.2 then off
            else if u.2.2.1 then if u.2.2.2 then off else quad (-16) 0 0 0 else off
          else
            if u.2.1.2 then if u.2.2.1 then off else if u.2.2.2 then quad 16 0 0 0 else off
            else off
      else
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then off
            else
              if u.2.2.1 then off else if u.2.2.2 then quad (-16) (-16) (-16) (-16) else off
          else
            if u.2.1.2 then if u.2.2.1 then if u.2.2.2 then off else quad 16 16 16 16 else off
            else off
        else
          if u.2.1.1 then
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad 0 (-8) (-8) 0
              else if u.2.2.2 then quad 0 8 8 16 else off
            else if u.2.2.1 then if u.2.2.2 then quad 16 8 8 0 else off else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then quad (-16) (-8) (-8) (-16) else off else off
            else off
  else
    if u.1.1.2 then
      if u.1.2.1 then
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then off
            else
              if u.2.2.1 then off else if u.2.2.2 then off else quad (-16) (-8) (-8) (-16)
          else
            if u.2.1.2 then if u.2.2.1 then off else if u.2.2.2 then off else quad 16 8 8 0
            else
              if u.2.2.1 then if u.2.2.2 then off else quad 0 8 8 16
              else if u.2.2.2 then quad 0 (-8) (-8) 0 else off
        else
          if u.2.1.1 then
            if u.2.1.2 then off
            else if u.2.2.1 then off else if u.2.2.2 then quad 16 16 16 16 else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad (-16) (-16) (-16) (-16) else off
            else off
      else
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then off
            else if u.2.2.1 then if u.2.2.2 then off else quad 16 0 0 0 else off
          else
            if u.2.1.2 then if u.2.2.1 then off else if u.2.2.2 then quad (-16) 0 0 0 else off
            else off
        else
          if u.2.1.1 then
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad 0 8 8 16
              else if u.2.2.2 then quad 0 (-8) (-8) 0 else off
            else
              if u.2.2.1 then if u.2.2.2 then quad (-16) (-8) (-8) (-16) else off else off
          else
            if u.2.1.2 then if u.2.2.1 then if u.2.2.2 then quad 16 8 8 0 else off else off
            else off
    else
      if u.1.2.1 then
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then if u.2.2.1 then off else if u.2.2.2 then off else quad 0 0 0 16
            else off
          else
            if u.2.1.2 then off
            else if u.2.2.1 then if u.2.2.2 then quad 0 0 0 (-16) else off else off
        else
          if u.2.1.1 then
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad 16 8 8 0
              else if u.2.2.2 then quad (-16) (-8) (-8) (-16) else off
            else if u.2.2.1 then if u.2.2.2 then quad 0 (-8) (-8) 0 else off else off
          else
            if u.2.1.2 then if u.2.2.1 then if u.2.2.2 then quad 0 8 8 16 else off else off
            else off
      else
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad (-16) (-8) (-8) (-16)
              else if u.2.2.2 then quad 16 8 8 0 else off
            else if u.2.2.1 then if u.2.2.2 then quad 0 8 8 16 else off else off
          else
            if u.2.1.2 then if u.2.2.1 then if u.2.2.2 then quad 0 (-8) (-8) 0 else off else off
            else off
        else off

def twoV : Table Eight Two := fun u =>
  if u.1.1.1 then
    if u.1.1.2 then
      if u.1.2.1 then
        if u.1.2.2 then off
        else
          if u.2.1.1 then
            if u.2.1.2 then off
            else
              if u.2.2.1 then off
              else if u.2.2.2 then off else quad (-256) (-2432) (-2432) (-256)
          else
            if u.2.1.2 then
              if u.2.2.1 then off else if u.2.2.2 then off else quad 256 (-1664) 1664 0
            else
              if u.2.2.1 then if u.2.2.2 then off else quad 0 1664 (-1664) 256
              else if u.2.2.2 then quad 0 2432 2432 0 else off
      else
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then off
            else
              if u.2.2.1 then off else if u.2.2.2 then off else quad (-256) 2176 2176 4352
          else
            if u.2.1.2 then
              if u.2.2.1 then off else if u.2.2.2 then off else quad 256 1920 (-1408) 256
            else
              if u.2.2.1 then if u.2.2.2 then off else quad 0 (-2432) (-2432) (-4864)
              else if u.2.2.2 then quad 0 (-1664) 1664 256 else off
        else
          if u.2.1.1 then
            if u.2.1.2 then if u.2.2.1 then off else if u.2.2.2 then off else quad 0 0 0 (-1408)
            else
              if u.2.2.1 then if u.2.2.2 then off else quad 256 512 2944 256
              else if u.2.2.2 then quad 256 (-256) (-2688) (-2944) else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad (-256) 256 1152 1408
              else if u.2.2.2 then quad (-256) (-512) (-1408) (-256) else off
            else if u.2.2.1 then if u.2.2.2 then quad 0 0 0 2944 else off else off
    else
      if u.1.2.1 then
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then off
            else
              if u.2.2.1 then off else if u.2.2.2 then off else quad 4352 2176 2176 (-256)
          else
            if u.2.1.2 then
              if u.2.2.1 then off else if u.2.2.2 then off else quad (-4864) (-2432) (-2432) 0
            else
              if u.2.2.1 then if u.2.2.2 then off else quad 256 (-1408) 1920 256
              else if u.2.2.2 then quad 256 1664 (-1664) 0 else off
        else
          if u.2.1.1 then
            if u.2.1.2 then
              if u.2.2.1 then off else if u.2.2.2 then off else quad 256 2944 512 256
            else
              if u.2.2.1 then if u.2.2.2 then off else quad (-1408) 0 0 0
              else if u.2.2.2 then quad (-2944) (-2688) (-256) 256 else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad 1408 1152 256 (-256)
              else if u.2.2.2 then quad 2944 0 0 0 else off
            else
              if u.2.2.1 then if u.2.2.2 then quad (-256) (-1408) (-512) (-256) else off
              else off
      else
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then
              if u.2.2.1 then off else if u.2.2.2 then off else quad 256 (-2688) (-256) (-2944)
            else
              if u.2.2.1 then if u.2.2.2 then off else quad (-2944) (-256) (-2688) 256
              else if u.2.2.2 then quad (-1408) (-1408) (-1408) (-1408) else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad 2944 2944 2944 2944
              else if u.2.2.2 then quad 1408 256 1152 (-256) else off
            else
              if u.2.2.1 then if u.2.2.2 then quad (-256) 1152 256 1408 else off else off
        else
          if u.2.1.1 then
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad (-256) (-2432) (-2432) (-256)
              else if u.2.2.2 then quad (-256) 2176 2176 4352 else off
            else
              if u.2.2.1 then if u.2.2.2 then quad 4352 2176 2176 (-256) else off else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then quad (-3840) (-1920) (-1920) (-3840) else off
              else off
            else off
  else
    if u.1.1.2 then
      if u.1.2.1 then
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then off
            else
              if u.2.2.1 then off
              else if u.2.2.2 then off else quad (-3840) (-1920) (-1920) (-3840)
          else
            if u.2.1.2 then
              if u.2.2.1 then off else if u.2.2.2 then off else quad 4352 2176 2176 (-256)
            else
              if u.2.2.1 then if u.2.2.2 then off else quad (-256) 2176 2176 4352
              else if u.2.2.2 then quad (-256) (-2432) (-2432) (-256) else off
        else
          if u.2.1.1 then
            if u.2.1.2 then
              if u.2.2.1 then off else if u.2.2.2 then off else quad (-256) 1152 256 1408
            else
              if u.2.2.1 then if u.2.2.2 then off else quad 1408 256 1152 (-256)
              else if u.2.2.2 then quad 2944 2944 2944 2944 else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad (-1408) (-1408) (-1408) (-1408)
              else if u.2.2.2 then quad (-2944) (-256) (-2688) 256 else off
            else
              if u.2.2.1 then if u.2.2.2 then quad 256 (-2688) (-256) (-2944) else off else off
      else
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then
              if u.2.2.1 then off
              else if u.2.2.2 then off else quad (-256) (-1408) (-512) (-256)
            else
              if u.2.2.1 then if u.2.2.2 then off else quad 2944 0 0 0
              else if u.2.2.2 then quad 1408 1152 256 (-256) else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad (-2944) (-2688) (-256) 256
              else if u.2.2.2 then quad (-1408) 0 0 0 else off
            else
              if u.2.2.1 then if u.2.2.2 then quad 256 2944 512 256 else off else off
        else
          if u.2.1.1 then
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad 256 1664 (-1664) 0
              else if u.2.2.2 then quad 256 (-1408) 1920 256 else off
            else
              if u.2.2.1 then if u.2.2.2 then quad (-4864) (-2432) (-2432) 0 else off else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then quad 4352 2176 2176 (-256) else off else off
            else off
    else
      if u.1.2.1 then
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then if u.2.2.1 then off else if u.2.2.2 then off else quad 0 0 0 2944
            else
              if u.2.2.1 then if u.2.2.2 then off else quad (-256) (-512) (-1408) (-256)
              else if u.2.2.2 then quad (-256) 256 1152 1408 else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad 256 (-256) (-2688) (-2944)
              else if u.2.2.2 then quad 256 512 2944 256 else off
            else if u.2.2.1 then if u.2.2.2 then quad 0 0 0 (-1408) else off else off
        else
          if u.2.1.1 then
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad 0 (-1664) 1664 256
              else if u.2.2.2 then quad 0 (-2432) (-2432) (-4864) else off
            else
              if u.2.2.1 then if u.2.2.2 then quad 256 1920 (-1408) 256 else off else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then quad (-256) 2176 2176 4352 else off else off
            else off
      else
        if u.1.2.2 then
          if u.2.1.1 then
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then off else quad 0 2432 2432 0
              else if u.2.2.2 then quad 0 1664 (-1664) 256 else off
            else
              if u.2.2.1 then if u.2.2.2 then quad 256 (-1664) 1664 0 else off else off
          else
            if u.2.1.2 then
              if u.2.2.1 then if u.2.2.2 then quad (-256) (-2432) (-2432) (-256) else off
              else off
            else off
        else off

end Chiral.Tiny
end Magnets
