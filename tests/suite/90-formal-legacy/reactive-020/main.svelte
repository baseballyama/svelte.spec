<script>
	let a = 1;
	let b = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	let s = 0;
	$: {
		console.log('s0', b);
		p = b + 1;
	}
	$: {
		console.log('s1', p);
		q = (p + 2) % 4;
	}
	$: {
		console.log('s2', a);
		r = a + 1;
	}
	$: {
		console.log('s3', b);
		s = (b + 3) % 2;
	}
	const steps = [
		() => { a = 5; b = 1; },
		() => { a = 0; a = 0; },
		() => { b = 1; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q} r={r} s={s}</output>
<button on:click={() => steps[step++]()}>next</button>
