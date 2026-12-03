<script>
	let x = $state(3);
	let c = $state(false);
	const steps = [
		() => {},
		() => { x = 1; },
		() => { x = 2; },
		() => { x = 10; c = true; },
	];
	let step = 0;
</script>

<output><svg><g><title>{x}</title></g></svg></output>
<button onclick={() => steps[step++]()}>next</button>
