<script>
	let x = $state(10);
	let c = $state(true);
	const steps = [
		() => {},
		() => { x = 2; },
		() => {},
		() => { x = 3; },
	];
	let step = 0;
</script>

<output><svg><g><rect width={'' + x} />e
  e
  c  b</g></svg></output>
<button onclick={() => steps[step++]()}>next</button>
