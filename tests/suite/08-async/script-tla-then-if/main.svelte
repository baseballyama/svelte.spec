<script>
	await 0;
	const condition = await true;
	let message = $derived('hello');
</script>

{#if condition}
	<p>{message}</p>
{:else}
	<p>nope</p>
{/if}
