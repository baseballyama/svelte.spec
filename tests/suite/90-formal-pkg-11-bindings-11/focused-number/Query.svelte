<script>
	let q = $state(1);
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
	<p>{await find(q)}</p>
	<input type="number" bind:value={q} />
	{#snippet pending()}pending{/snippet}
</svelte:boundary>
