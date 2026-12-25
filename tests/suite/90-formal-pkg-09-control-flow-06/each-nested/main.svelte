<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([{ p: { q: [1, { b: 2 }] }, r: [[3]] }]);
	const steps = [
		() => { items[0].p.q[1].b = 4; },
		() => { items[0].p = { q: [5, { b: 6 }] }; },
		() => { items[0].r[0][0] = 7; },
	];
	let step = 0;
</script>

<output>{#each items as { p: { q: [a, { b }] }, r: [[c]] }}<p>{a}|{b}|{c}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
