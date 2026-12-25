<script>
	let act = () => {};
	const other = () => {
		act = other;
	};
</script>

<svelte:element this={'p'} use:act></svelte:element>
