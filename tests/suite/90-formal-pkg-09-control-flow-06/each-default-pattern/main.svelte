<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([{}, { p: [3, 4] }, { q: { c: 5 } }]);
	let n = $state(1);
	const steps = [
		() => { n = 6; },
		() => { items[0].p = [7, 8]; },
		() => { items[1].p = undefined; },
	];
	let step = 0;
</script>

<output>{#each items as { p: [a, b] = (console.log(0), [n, 2]), q: { c } = (console.log(1), { c: a }) }}<p>{a}|{b}|{c}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
