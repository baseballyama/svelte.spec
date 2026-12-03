<script>
	let x = $state(10);
	let c = $state(true);
	const steps = [
		() => { x = 3; },
		() => { x = 2; },
		() => { x = 1; },
		() => { x = 2; },
	];
	let step = 0;
</script>

<output><p>a <!--c-->  <!--c-->
b {x}</p></output>
<button onclick={() => steps[step++]()}>next</button>
