<script>
	let x = $state(10);
	let c = $state(true);
	const steps = [
		() => {},
		() => { x = 3; },
		() => { x = 2; },
		() => {},
	];
	let step = 0;
</script>
<output> <div>
d<!--c-->
{x} c  d </div> t </output><button onclick={() => steps[step++]()}>next</button>
