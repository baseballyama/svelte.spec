<script>
	let act = () => {};
	const other = () => {
		act = other;
	};
</script>

{#each [other] as i, act}<p use:act></p>{/each}
