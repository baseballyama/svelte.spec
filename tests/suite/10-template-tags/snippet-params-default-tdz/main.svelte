<svelte:boundary onerror={(e) => console.log(e.name)}>
	{#snippet f(a = b, b = 1)}<p data-a={a}>{b}</p>{/snippet}
	{@render f()}
</svelte:boundary>
