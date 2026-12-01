<script>
	let p = $state(Promise.resolve('x'));
</script>

{#await p}
	w
{:catch e}
	<input bind:value={e} />
{/await}
