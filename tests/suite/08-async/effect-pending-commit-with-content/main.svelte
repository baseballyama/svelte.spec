<script>
	let resolvers = [];

	function load(value) {
		return new Promise((resolve) => resolvers.push(() => resolve(value)));
	}

	let value = $state(0);
</script>

<button onclick={() => value++}>increment</button>
<button onclick={() => resolvers.splice(0).forEach((fn) => fn())}>resolve</button>

<svelte:boundary>
	<output>
		{#key value}
			{const title = $derived(await load(`title ${value}`))}
			<h2>{title}</h2>
		{/key}
		<p>{$effect.pending()}</p>
	</output>

	{#snippet pending()}
		<p>loading</p>
	{/snippet}
</svelte:boundary>
