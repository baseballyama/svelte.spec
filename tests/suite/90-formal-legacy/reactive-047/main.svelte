<script>
	let a = 3;
	let b = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	let s = 0;
	$: {
		console.log('s0');
	}
	$: {
		console.log('s1', b);
		s = b + 1;
	}
	$: {
		console.log('s2', b, a);
		p = b + 1;
	}
	$: {
		console.log('s3');
	}
	$: {
		console.log('s4', p);
		r = p + 3;
	}
	$: {
		console.log('s5', a);
		q = a + 0;
	}
	const steps = [
		() => { b = 2; },
		() => { a = 3; b = 5; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q} r={r} s={s}</output>
<button on:click={() => steps[step++]()}>next</button>
