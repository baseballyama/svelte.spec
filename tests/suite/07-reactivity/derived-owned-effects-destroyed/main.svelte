<script>
	let count = $state(0);
	let d = $derived.by(() => {
		const c = count;
		$effect(() => {
			console.log('effect ' + c);
			return () => console.log('teardown ' + c);
		});
		return c;
	});
</script>

<button onclick={() => count++}>inc</button>
<p>{d}</p>
