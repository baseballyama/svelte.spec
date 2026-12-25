<script>
	let act = () => {};
	const other = () => {
		act = other;
	};
</script>

{#if other}{@const act = other}<p></p>{:else}<p use:act></p>{/if}
