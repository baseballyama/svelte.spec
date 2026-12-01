<script>
	let p = $state(Promise.resolve('x'));
</script>

{#await p then v}
	<input bind:value={v} />
{/await}
