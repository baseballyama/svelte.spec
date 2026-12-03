<script>
	let a = 2;
	let b = 0;
	let c = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	let s = 0;
	$: {
		console.log('s0', b, c);
		p = (b + c + 1) % 4;
	}
	$: {
		console.log('s1', b, r);
		q = b + 1;
		r = r + 2;
		s = (r + 1) % 3;
	}
	const steps = [
		() => { b = 0; a = 0; },
		() => { b = 5; },
		() => { c = 5; },
		() => { c = 2; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q} r={r} s={s}</output>
<button on:click={() => steps[step++]()}>next</button>
