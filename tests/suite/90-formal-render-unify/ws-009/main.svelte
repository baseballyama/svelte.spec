<script>
	let x = $state(10);
	let c = $state(true);
	const steps = [
		() => { x = 2; },
		() => {},
		() => {},
		() => { x = 1; },
	];
	let step = 0;
</script>

<output><pre>
<!--c-->{x}{x}e
 </pre></output>
<button onclick={() => steps[step++]()}>next</button>
