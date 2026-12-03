<script>
	let mode = $state(false);
	let s = $state(0);
	const d = $derived(s);
	$effect(() => {
		if (mode) {
			console.log('s ' + s);
			if (s === 0) s = 1;
		} else {
			console.log('d ' + d);
		}
	});
</script>

<button onclick={() => (mode = true)}>mode</button>
