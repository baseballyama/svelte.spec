<script>
	let query = $state('');
	const pending = [];

	function find(q) {
		if (q === '') return q;
		return new Promise((resolve) => pending.push(() => resolve(q)));
	}

	export function resolve_first() {
		pending.shift()?.();
	}
</script>

<svelte:boundary>
	<p>{await find(query)}</p>
	<input bind:value={query} />

	{#snippet pending()}
		<p>loading...</p>
	{/snippet}
</svelte:boundary>
