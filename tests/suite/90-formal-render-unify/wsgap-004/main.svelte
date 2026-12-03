<script>
	let x = $state(10);
	let c = $state(true);
	const steps = [
		() => { x = 2; },
		() => { x = 1; },
		() => {},
		() => { x = 2; },
	];
	let step = 0;
</script>

<output><svg><text>a<!--c--> <!--c--> b{x}</text></svg></output>
<button onclick={() => steps[step++]()}>next</button>
