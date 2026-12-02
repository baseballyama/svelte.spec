<script>
	let promise = $state(Promise.resolve(''));
</script>

{#await promise then value}
	<input bind:value />
{/await}
