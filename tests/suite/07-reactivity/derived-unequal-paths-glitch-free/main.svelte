<script>
	let a = $state(1);
	const b = $derived(a + 1);
	const c = $derived(b + 1);
	const d = $derived.by(() => {
		console.log('d ' + a + ' ' + c);
		return a + c;
	});
	$effect(() => {
		console.log('effect ' + d);
	});
</script>

<button onclick={() => a++}>inc</button>
