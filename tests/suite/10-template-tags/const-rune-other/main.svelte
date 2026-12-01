{#if true}
	{@const x = $state.snapshot({ a: 1 })}
	{@const y = $effect.tracking()}
	{x.a} {y}
{/if}
