<svelte:boundary onerror={(e) => console.log(e.name)}>
	{#snippet f({ a })}<p>[{a}]</p>{/snippet}
	{@render f()}
</svelte:boundary>
<svelte:boundary onerror={(e) => console.log(e.name)}>
	{#snippet g([b])}<p>[{b}]</p>{/snippet}
	{@render g(null)}
</svelte:boundary>
