<script>
	let promise = $state(Promise.resolve(''));
</script>

{#await promise}
	<p>...</p>
{:catch error}
	<input bind:value={error} />
{/await}
