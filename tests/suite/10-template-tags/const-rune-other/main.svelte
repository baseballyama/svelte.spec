{#if true}
	{@const x = $state.snapshot({ a: 1 })}
	{@const y = $effect.tracking()}
	{@const z = $effect.pending()}
	{@const w = $inspect(1)}
	{x.a} {y} {z} {typeof w}
{/if}
