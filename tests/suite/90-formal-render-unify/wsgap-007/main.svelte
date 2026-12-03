<script>
	let x = $state(3);
	let c = $state(true);
	const steps = [
		() => { x = 2; },
		() => { x = 10; },
		() => {},
		() => { x = 1; },
	];
	let step = 0;
</script>

<output><div>a
<!--c-->  <!--c-->
<!--c--> <!--c--> b{x}</div></output>
<button onclick={() => steps[step++]()}>next</button>
