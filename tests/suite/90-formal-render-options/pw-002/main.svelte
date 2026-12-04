<script>
	let x = $state(1);
	let c = $state(true);
	const steps = [
		() => { x = 3; },
		() => { x = 2; },
		() => {},
		() => { x = 10; },
	];
	let step = 0;
</script>
<output> <p><i>k {x}</i>
d{x}
d</p> </output><button onclick={() => steps[step++]()}>next</button>
