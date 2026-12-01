<script>
	let n = $state(1);
	let inner;
	let d = $derived.by(() => {
		let local = $state(n * 10);
		inner = {
			get value() { return local; },
			set value(v) { local = v; }
		};
		local += 1;
		console.log('evaluate ' + local);
		return local;
	});
	$effect(() => {
		console.log('effect ' + d);
	});
</script>

<button onclick={() => { inner.value = 100; }}>write owned</button>
<button onclick={() => n++}>n</button>
