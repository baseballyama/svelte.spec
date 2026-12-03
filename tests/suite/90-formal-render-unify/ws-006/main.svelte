<script>
	let x = $state(3);
	let c = $state(true);
	const steps = [
		() => {},
		() => { x = 2; },
		() => {},
		() => { x = 1; },
	];
	let step = 0;
</script>

<output><svg><g>{x}{x}{x}{x}<rect width={'' + x} /><!--c--></g></svg></output>
<button onclick={() => steps[step++]()}>next</button>
