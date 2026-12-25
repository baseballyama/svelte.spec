<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([{}, { a: 2 }]);
	const steps = [
		() => { items[0] = {}; },
		() => { items.push({ b: 3 }); },
		() => { items[1] = { a: undefined }; },
		() => { items.pop(); },
		() => { items.reverse(); },
	];
	let step = 0;
</script>

<output>{#each items as { a = (console.log(0), 1), b = (console.log(1), a) }}<p>{a}|{b}|{a}|{b}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
