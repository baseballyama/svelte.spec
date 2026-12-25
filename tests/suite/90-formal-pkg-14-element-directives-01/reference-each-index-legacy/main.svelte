<script>
	export let act;
	const other = () => {};
</script>

{#each [other] as i, act}<p use:act></p>{/each}
