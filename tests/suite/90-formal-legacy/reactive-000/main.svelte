<script>
	let x = 0;
	$: {
		console.log('s0', x);
	}
	$: {
		console.log('s1');
	}
	$: {
		console.log('s2');
		x = 1;
	}
	const steps = [
		() => { x = 5; },
	];
	let step = 0;
</script>

<output>x={x}</output>
<button on:click={() => steps[step++]()}>next</button>
