<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([{ a: 1, c: [] }, { a: 2, b: 5, c: [] }, { a: 3, c: [9] }]);
	const steps = [
		() => { items[0].a = 10; },
		() => { items[1].b = undefined; },
		() => { items[2].c = []; },
		() => { items[0].b = 20; },
	];
	let step = 0;
</script>

<output>{#each items as { a, b = (console.log(0), a + 1), c: [d = (console.log(1), b + a)] }}<p>{a}|{b}|{d}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
