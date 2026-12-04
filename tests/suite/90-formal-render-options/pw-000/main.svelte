<script>
	let x = $state(3);
	let c = $state(true);
	const steps = [
		() => { x = 10; },
		() => {},
		() => {},
		() => {},
	];
	let step = 0;
</script>
<output> s <p><i>k {x}</i>{x}<i> k{x}</i><!--c-->
 </p> t </output><button onclick={() => steps[step++]()}>next</button>
