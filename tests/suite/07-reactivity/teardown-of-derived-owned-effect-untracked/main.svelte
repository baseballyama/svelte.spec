<script>
	let x = $state(0);
	let n = $state(0);
	const d = $derived.by(() => {
		const v = n;
		$effect(() => {
			return () => console.log('teardown ' + x);
		});
		return v;
	});
	$effect(() => {
		console.log('reader ' + d);
	});
</script>

<button onclick={() => n++}>n</button>
<button onclick={() => x++}>x</button>
