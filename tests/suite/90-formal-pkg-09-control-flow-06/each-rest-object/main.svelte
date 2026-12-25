<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([{ z: 0, a: 1, m: 2, n: 3 }, { 3: 4, a: 5, 1: 6 }]);
	let k = $state('m');
	const steps = [
		() => { k = 'z'; },
		() => { items[0].y = 7; },
		() => { items[1] = { n: 8 }; },
		() => { items[1].n = 9; },
	];
	let step = 0;
</script>

<output>{#each items as { a, [k]: b, 3: c, ...r }}<p>{a}|{J(b)}|{J(c)}|{J(r)}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
