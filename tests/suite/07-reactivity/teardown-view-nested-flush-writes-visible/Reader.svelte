<script>
	let { state } = $props();

	$effect(() => {
		state.s;
		return () => console.log(`${state.s} ${state.u}`);
	});
</script>
