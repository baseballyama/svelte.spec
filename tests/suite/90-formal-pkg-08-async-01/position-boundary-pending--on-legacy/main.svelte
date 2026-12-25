<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<svelte:boundary>
	<p>{await get(1)}</p>
	{#snippet pending()}<p>x</p>{/snippet}
</svelte:boundary>
