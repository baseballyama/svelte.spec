<script>
	let x = $state(3);
	let c = $state(true);
	const steps = [
		() => { x = 10; },
		() => {},
		() => {},
		() => {},
	];
	let step = 0;
</script>

<output><p>a <!--c--> <!--c--> <!--c--> b{x}</p></output>
<button onclick={() => steps[step++]()}>next</button>
