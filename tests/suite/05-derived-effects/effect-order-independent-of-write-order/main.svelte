<script>
	let a = $state(1);
	let b = $state(1);
	let c = $state(1);
	let d = $derived(c);

	$effect(() => {
		console.log({ a });
	});
	$effect(() => {
		console.log({ b });
	});
	$effect(() => {
		console.log({ d });
	});

	function increment() {
		c += 1;
		b += 1;
		a += 1;
	}
</script>

<button onclick={increment}>increment</button>
