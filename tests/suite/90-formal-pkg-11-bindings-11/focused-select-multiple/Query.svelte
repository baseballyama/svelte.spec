<script>
	let q = $state([1]);
	let runs = [];
	const find = (value) => new Promise((fulfil) => runs.push({ value, fulfil }));
	export function assign(value) {
		q = value;
	}
	export function resolve(value) {
		for (const p of runs) if (p.value === value) p.fulfil(value);
		runs = runs.filter((p) => p.value !== value);
	}
</script>

<svelte:boundary>
	<p>{await find(q[0])}</p>
	<select multiple bind:value={q}>
		<option value={1}>1</option>
		<option value={2}>2</option>
		<option value={3}>3</option>
		<option value={4}>4</option>
	</select>
	{#snippet pending()}pending{/snippet}
</svelte:boundary>
