<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([{ id: 1, a: 'x' }, { id: 5, p: [2], z: 3 }, { id: 9 }]);
	const steps = [
		() => { items.reverse(); },
		() => { items[0].a = 'y'; },
		() => { items = [items[2], { id: 20, p: [7] }, items[0]]; },
		() => { items[2] = { id: 9, a: 'w', q: 8 }; },
		() => { items.shift(); },
	];
	let step = 0;
</script>

<output>{#each items as { id, a = (console.log(0), id + 1), p: [b = (console.log(1), a)] = (console.log(2), []), ...r } (id)}<p>{id}|{a}|{b}|{J(r)}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
