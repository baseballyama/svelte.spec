<script>
	let a = 3;
	let b = 0;
	let p = 0;
	let q = 0;
	$: {
		console.log('s0');
	}
	$: {
		console.log('s1');
	}
	$: {
		console.log('s2', p, b);
		q = p + 2;
	}
	$: {
		console.log('s3', b);
		p = b + 2;
	}
	const steps = [
		() => { b = 5; },
		() => { a = 5; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q}</output>
<button on:click={() => steps[step++]()}>next</button>
