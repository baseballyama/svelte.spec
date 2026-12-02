<script>
	let promise = $state(Promise.resolve('x'));
</script>

{#await promise}
	w
{:then value}
	<input bind:value />
{/await}
