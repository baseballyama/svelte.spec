<script>
	let open = $state(false);
	const cached = {
		then(resolve) {
			resolve?.('cached');
		}
	};
</script>

<button onclick={() => (open = true)}>open</button>
{#if open}
	{#await cached then value}<p>{value}</p>{/await}
	<output>{await Promise.resolve('child')}</output>
{/if}
