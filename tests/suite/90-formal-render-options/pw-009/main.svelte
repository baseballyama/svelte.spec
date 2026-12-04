<script>
	let x = $state(1);
	let c = $state(true);
	const steps = [
		() => { x = 2; },
		() => {},
		() => { x = 10; },
		() => {},
	];
	let step = 0;
</script>
<output> <pre>
<!--c-->
<i> k{x}</i> <!--c-->
	</pre> 
</output><button onclick={() => steps[step++]()}>next</button>
