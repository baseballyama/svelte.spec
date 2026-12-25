<script>
	let act = () => {};
	const other = () => {
		act = other;
	};
</script>

{#if other}<div>{#each [1] as i}<b use:act={i}></b>{/each}</div>{/if}
