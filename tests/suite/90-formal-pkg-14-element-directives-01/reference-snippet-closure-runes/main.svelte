<script>
	let act = () => {};
	const other = () => {
		act = other;
	};
</script>

{#snippet s(i)}<p use:act={i}></p>{/snippet}{@render s(other)}
