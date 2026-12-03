<script>
	let c = $state(true);
	let x = $state(0);
	const d = $derived(x);
	const e = $derived(c ? d : 0);
	$effect(() => {
		if (!c) console.log('d ' + d);
		console.log('e ' + e);
	});

	// a check of the state of the runtime (see the test's description)
	let useA = $state(true);
	let a = $state(0);
	let b = $state(0);
	const check = $derived.by(() => {
		console.log('check evaluate');
		return useA ? a : b;
	});
	$effect(() => {
		check;
	});
</script>

<button onclick={() => (c = false)}>c</button>
<button onclick={() => x++}>x</button>
<button onclick={() => (useA = false)}>use b</button>
<button onclick={() => a++}>a</button>
