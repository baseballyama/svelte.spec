<script>
	let x = $state(10);
	let c = $state(true);
	const steps = [
		() => {},
		() => { x = 3; },
		() => {},
		() => { x = 10; },
	];
	let step = 0;
</script>
<output>
 <p>a {x}
</p> 
</output><button onclick={() => steps[step++]()}>next</button>
