<script>
	let x = $state(2);
	let c = $state(true);
	const steps = [
		() => {},
		() => {},
		() => {},
		() => { x = 3; },
	];
	let step = 0;
</script>
<output> s <p><i>k {x}</i>{x}  <i> k{x}</i>{x} c  d </p> t </output><button onclick={() => steps[step++]()}>next</button>
