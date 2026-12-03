<script>
	let x = $state(10);
	let c = $state(true);
	const steps = [
		() => {},
		() => {},
		() => { x = 1; },
		() => { x = 3; },
	];
	let step = 0;
</script>

<output><svg><text>a <!--c-->  <!--c-->
<!--c-->
<!--c--> b{x}</text></svg></output>
<button onclick={() => steps[step++]()}>next</button>
