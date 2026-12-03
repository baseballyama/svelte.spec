<script>
	class Box {
		v = $state(0);
	}
	let box = null;
	// created outside the effect: an ordinary dependency of the effect
	const d = $derived(box === null ? -1 : box.v * 2);
	$effect(() => {
		// the source behind box.v is created by this run, so it is owned by the run
		box = new Box();
		console.log('run ' + d);
		box.v = 1;
	});
</script>
