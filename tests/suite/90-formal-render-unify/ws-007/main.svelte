<script>
	let x = $state(10);
	let c = $state(true);
	const steps = [
		() => { x = 1; },
		() => { x = 2; },
		() => {},
		() => { x = 10; },
	];
	let step = 0;
</script>

<output><pre>
x <!--c--> c 
d</pre></output>
<button onclick={() => steps[step++]()}>next</button>
