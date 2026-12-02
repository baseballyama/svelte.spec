<script>
	let count = $state(1);

	async function getDouble(count) {
		return count * 2;
	}

	const double = $derived(await getDouble(count));
</script>

Count: {count}

{#snippet show(num)}
	{num}
{/snippet}

Double: {@render show(double)}
