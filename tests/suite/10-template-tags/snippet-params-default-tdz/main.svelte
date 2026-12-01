<svelte:boundary onerror={(e) => console.log(e.name)}>
	{#snippet f(a = b, b = 1)}<p>{a} {b}</p>{/snippet}
	{@render f()}
</svelte:boundary>
