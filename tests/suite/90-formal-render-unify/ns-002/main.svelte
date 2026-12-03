<script>
	let x = $state(10);
	let c = $state(true);
	const steps = [
		() => { x = 3; },
		() => { c = false; },
		() => { x = 10; c = true; },
		() => { x = 3; c = false; },
	];
	let step = 0;
</script>

<output><svg><g><a><circle r={'' + x} /></a></g></svg></output>
<button onclick={() => steps[step++]()}>next</button>
