<script>
	let x = $state(2);
	let c = $state(true);
	const steps = [
		() => {},
		() => {},
		() => { x = 3; },
		() => { x = 1; },
	];
	let step = 0;
</script>

<output><svg><text>a<!--c-->  <!--c-->
<!--c-->
<!--c-->b{x}</text></svg></output>
<button onclick={() => steps[step++]()}>next</button>
