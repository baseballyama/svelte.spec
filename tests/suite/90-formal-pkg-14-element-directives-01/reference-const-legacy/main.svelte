<script>
	export let act;
	const other = () => {};
</script>

{#if other}{@const act = other}<p use:act></p>{/if}
