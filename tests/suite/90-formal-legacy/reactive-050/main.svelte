<script>
	let a = 1;
	let b = 0;
	let p = 0;
	let q = 0;
	let r = 0;
	$: {
		console.log('s0', b);
		p = b + 1;
		q = b + 2;
		r = b + 2;
	}
	const steps = [
		() => { b = 2; b = 3; },
		() => { b = 2; a = 3; },
		() => { b = 3; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q} r={r}</output>
<button on:click={() => steps[step++]()}>next</button>
