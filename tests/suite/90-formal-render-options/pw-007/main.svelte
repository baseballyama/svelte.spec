<script>
	let x = $state(10);
	let c = $state(true);
	const steps = [
		() => { x = 2; },
		() => {},
		() => { x = 10; },
		() => { x = 1; },
	];
	let step = 0;
</script>
<output> <p>{x}{x}a a 
<!--c--></p> t </output><button onclick={() => steps[step++]()}>next</button>
