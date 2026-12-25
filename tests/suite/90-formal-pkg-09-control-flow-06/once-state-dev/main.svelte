<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([[], [undefined, 1], [2]]);
	let n = $state(1);
	let m = $state(2);
	const steps = [
		() => { n = 5; },
		() => { m = 6; },
		() => { n = 7; m = 8; },
	];
	let step = 0;
</script>

<output>{#each items as [a = (console.log(0), n), b = (console.log(1), m)]}<p>{a}|{a}|{b}|{b}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
