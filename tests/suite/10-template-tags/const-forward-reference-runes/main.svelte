<svelte:options runes />

{#if true}
	<svelte:boundary onerror={(e) => console.log(e.name)}>
		{@const a = b + 1}
		{@const b = 1}
		<p data-a={a}>rendered</p>
	</svelte:boundary>
{/if}
