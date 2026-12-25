<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([{ a: 1, b: 'x' }, { b: null, a: 2 }]);
	const steps = [
		() => { items[1].b = 3; },
		() => { items[0] = { a: 4 }; },
		() => { items.push({ a: 5, b: 'y', c: 'z' }); },
		() => { items.reverse(); },
		() => { items.shift(); },
	];
	let step = 0;
</script>

<output>{#each items as { a, b: c }}<p>{a}|{J(c)}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
