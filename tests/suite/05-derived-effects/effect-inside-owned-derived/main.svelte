<script>
	let count = $state(0);
	const box = $derived.by(() => {
		const c = count;
		$effect(() => {
			console.log('effect ' + c);
			return () => console.log('teardown ' + c);
		});
		return { c };
	});
</script>

<button onclick={() => count++}>inc</button>
<output>{box.c}</output>
