<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([{ a: undefined }, {}, { a: null }, { a: 0 }, { a: false }, { a: '' }]);
	const steps = [
		() => { items[0].a = 2; },
		() => { items[0].a = undefined; },
		() => { items[2].a = undefined; },
		() => { items[1].a = null; },
	];
	let step = 0;
</script>

<output>{#each items as { a = (console.log(0), 1) }}<p>{J(a)}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
