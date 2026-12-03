<script>
	let x = $state(3);
	let c = $state(true);
	const steps = [
		() => { x = 1; },
		() => { x = 10; },
		() => {},
		() => {},
	];
	let step = 0;
</script>

<output><svg><g><rect width={'' + x} />{x} 
	{x}
	</g></svg></output>
<button onclick={() => steps[step++]()}>next</button>
