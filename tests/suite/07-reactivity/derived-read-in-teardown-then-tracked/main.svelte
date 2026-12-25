<script>
	let a = $state(0);
	let b = $state(0);
	const double = $derived(b * 2);

	$effect(() => {
		const first = a;
		const destroy = $effect.root(() => () => {
			double;
		});
		destroy();
		console.log(first + a + b);
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
