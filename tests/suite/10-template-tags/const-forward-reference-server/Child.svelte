<svelte:options runes />

{#if true}
	{@const a = b + 1}
	{@const b = 1}
	<p>{a}</p>
{/if}
