<script>
	let act = () => {};
	const other = () => {
		act = other;
	};
</script>

{#each [other] as act}<p></p>{:else}<p use:act></p>{/each}
