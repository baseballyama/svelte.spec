<script>
	const act = () => console.log('instance');
</script>

{#each [() => console.log('inner')] as act}<p use:act></p>{/each}
