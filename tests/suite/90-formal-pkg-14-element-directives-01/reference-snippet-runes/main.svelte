<script>
	let act = () => {};
	const other = () => {
		act = other;
	};
</script>

{#snippet s(act)}<p use:act></p>{/snippet}{@render s(other)}
