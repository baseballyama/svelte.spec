<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([{ x0: 'p' }, { b: 4, x1: 'q', x2: 's' }]);
	let k = $state('x');
	const steps = [
		() => { items.unshift({ a: 7, x0: 'r' }); },
		() => { items[2].b = undefined; },
		() => { items.reverse(); },
	];
	let step = 0;
</script>

<output>{#each items as { a = (console.log(0), i), b = (console.log(1), a + i), [k + i]: c }, i}<p>{i}|{a}|{b}|{c}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
