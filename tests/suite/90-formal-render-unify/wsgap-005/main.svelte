<script>
	let x = $state(2);
	let c = $state(true);
	const steps = [
		() => {},
		() => {},
		() => { x = 1; },
		() => { x = 10; },
	];
	let step = 0;
</script>

<output><p>a
<!--c-->
<!--c--> <!--c-->
<!--c--> b{x}</p></output>
<button onclick={() => steps[step++]()}>next</button>
