<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([new Set([1, 2, 3, 4]), new Set([5])]);
	const steps = [
		() => { items[1] = [6, 0]; },
		() => { items[0] = new Set([8, undefined, 9]); },
	];
	let step = 0;
</script>

<output>{#each items as [a, b = (console.log(0), 7), ...r]}<p>{a}|{b}|{J(r)}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
