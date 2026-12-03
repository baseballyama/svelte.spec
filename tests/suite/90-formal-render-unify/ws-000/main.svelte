<script>
	let x = $state(1);
	let c = $state(true);
	const steps = [
		() => {},
		() => {},
		() => { x = 10; },
		() => {},
	];
	let step = 0;
</script>

<output><p>a <!--c-->  </p></output>
<button onclick={() => steps[step++]()}>next</button>
