<script>
	let a = $state(1);
	const b = await a;
	const c = $derived(await a);
</script>

{await b}{#if await c}x{/if}{#each await [a] as x}{x}{/each}
