<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([{ b: 1 }, { a: 5, b: 2 }, { b: 3, c: 4 }]);
	let n = $state(0);
	const steps = [
		() => { n = 1; },
		() => { items[0].x = 1; },
		() => { items[1].c = 6; },
		() => { items[2].b = 7; },
		() => { items[0].b = 8; },
	];
	let step = 0;
</script>

<output>{#each items as { a = (console.log(0), 1), b, c = (console.log(1), b + a) }}<p>{a}|{a}|{c}|{b}|{c}|{a}|{n}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
