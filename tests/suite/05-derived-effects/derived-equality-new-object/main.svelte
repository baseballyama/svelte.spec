<script>
	let n = $state(0);
	let d = $derived({ even: n % 2 === 0 });
	let e = $derived(n % 2 === 0);
	$effect(() => {
		console.log('object', d.even);
	});
	$effect(() => {
		console.log('boolean', e);
	});
</script>

<button onclick={() => (n += 2)}>inc</button>
