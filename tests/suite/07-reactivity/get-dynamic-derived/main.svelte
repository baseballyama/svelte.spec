<script>
	let useA = $state(true);
	let a = $state(0);
	let b = $state(0);
	const d = $derived.by(() => {
		console.log('evaluate');
		return useA ? a : b;
	});
	$effect(() => {
		console.log('effect ' + d);
	});
</script>

<button onclick={() => (useA = false)}>use b</button>
<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
