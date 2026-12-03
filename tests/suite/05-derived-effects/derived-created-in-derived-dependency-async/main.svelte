<script>
	let n = $state(1);
	const outer = $derived.by(() => {
		console.log('outer eval');
		const inner = $derived(n * 2);
		return inner;
	});
	$effect(() => {
		console.log('effect ' + outer);
	});
</script>

<button onclick={() => n++}>inc</button>
