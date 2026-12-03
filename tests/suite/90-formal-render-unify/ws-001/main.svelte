<script>
	let x = $state(2);
	let c = $state(true);
	const steps = [
		() => { x = 10; },
		() => {},
		() => {},
		() => {},
	];
	let step = 0;
</script>

<output><svg><g>{x} b<rect width={'' + x} /> <!--c--></g></svg></output>
<button onclick={() => steps[step++]()}>next</button>
