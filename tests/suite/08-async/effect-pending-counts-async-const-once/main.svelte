<script>
	let value = $state(0);
	let resolve;

	function load(n) {
		return n === 0 ? 0 : new Promise((fulfil) => (resolve = () => fulfil(n)));
	}
</script>

<button onclick={() => (value += 1)}>change</button>
<button onclick={() => resolve()}>resolve</button>

<svelte:boundary>
	{#key value}
		{@const title = await load(value)}
		<h2>{title}</h2>
	{/key}
	<span>{$effect.pending()}</span>
	{#snippet pending()}loading{/snippet}
</svelte:boundary>
