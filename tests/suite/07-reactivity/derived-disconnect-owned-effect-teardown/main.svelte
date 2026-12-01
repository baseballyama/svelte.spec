<script>
	let show = $state(true);
	let y = $state(0);
	let x = $state(0);
	let d = $derived.by(() => {
		$effect(() => {
			console.log('U run');
			return () => console.log('U teardown show=' + show + ' y=' + y);
		});
		$effect(() => {
			console.log('V y=' + y);
		});
		return x;
	});
	$effect(() => {
		console.log('E show=' + show);
		if (show) d;
	});
</script>

<button onclick={() => (show = false)}>hide</button>
<button onclick={() => (show = true)}>show</button>
<button onclick={() => y++}>y</button>
