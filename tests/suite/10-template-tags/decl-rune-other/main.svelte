{const x = $state.snapshot({ a: 1 })}
{const y = $effect.tracking()}
{const w = $inspect(1)}
{x.a} {y} {typeof w}
