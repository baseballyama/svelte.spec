<script>
	let x = 0;
	let y = 0;
	$: {
		console.log('s0', y, x);
	}
	$: {
		console.log('s1');
		x = 1;
	}
	$: {
		console.log('s2');
		y = 2;
	}
	const steps = [
		() => { y = 7; },
	];
	let step = 0;
</script>

<output>x={x} y={y}</output>
<button on:click={() => steps[step++]()}>next</button>
