<script>
	export let act;
	const other = () => {};
</script>

{#snippet s(act)}<p use:act></p>{/snippet}{@render s(other)}
