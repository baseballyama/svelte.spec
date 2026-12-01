<script>
	let value = $state('a');
	const pending = [];

	function find(q) {
		if (q === 'a') return q;
		return new Promise((resolve) => pending.push(() => resolve(q)));
	}

	export function resolve_first() {
		pending.shift()?.();
	}
</script>

<svelte:boundary>
	<p>{await find(value)}</p>
	<select bind:value>
		<option>a</option>
		<option>b</option>
		<option>c</option>
	</select>

	{#snippet pending()}
		<p>loading...</p>
	{/snippet}
</svelte:boundary>
