<script>
	let x = $state(1);
	let c = $state(true);
	const steps = [
		() => {},
		() => {},
		() => { x = 3; },
		() => {},
	];
	let step = 0;
</script>

<output><p><i>{x}</i><!--c-->
d<!--c--></p></output>
<button onclick={() => steps[step++]()}>next</button>
