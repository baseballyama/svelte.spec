<script>
	export let act;
	const other = () => {};
</script>

{#snippet s(i)}<p use:act={i}></p>{/snippet}{@render s(other)}
