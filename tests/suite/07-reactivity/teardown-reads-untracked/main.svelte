<script>
	let a = $state(0);
	let b = $state(0);
	let x = $state(0);
	let s = $state(0);
	$effect(() => {
		console.log('effect ' + a);
		return () => {
			console.log('teardown ' + b);
		};
	});
	let d = $derived.by(() => {
		const v = x;
		$effect(() => () => console.log('U teardown s=' + s));
		return v;
	});
	$effect(() => {
		console.log('E d=' + d);
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
<button onclick={() => x++}>x</button>
<button onclick={() => s++}>s</button>
