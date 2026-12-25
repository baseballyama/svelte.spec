<script>
	export let act;
	const other = () => {};
</script>

{#each [other] as act}<p></p>{:else}<p use:act></p>{/each}
