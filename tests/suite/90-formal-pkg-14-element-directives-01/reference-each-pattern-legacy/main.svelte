<script>
	export let act;
	const other = () => {};
</script>

{#each [other] as { act }}<p use:act.b></p>{/each}
