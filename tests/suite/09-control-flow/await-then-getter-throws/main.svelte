<script>
	let throwing = $state(false);
	const bad = {
		get then() {
			throw new Error('then getter');
		}
	};
</script>

<button onclick={() => (throwing = true)}>bad</button>
<svelte:boundary>
	<output>{#await throwing ? bad : 1}<i>pending</i>{:then v}<b>{v}</b>{/await}</output>
	{#snippet failed(error)}<p>{error.message}</p>{/snippet}
</svelte:boundary>
