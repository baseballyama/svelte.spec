<script>
	let act = () => {};
	const other = () => {
		act = other;
	};
</script>

{#each [other] as { act }}<p use:act.b></p>{/each}
