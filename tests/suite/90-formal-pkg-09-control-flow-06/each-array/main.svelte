<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([[1, 2, 3, 4, 5], [6], []]);
	const steps = [
		() => { items[0][2] = 7; },
		() => { items[1] = [8, 9, 10]; },
		() => { items[2].push(11, 12, 13, 14); },
		() => { items[0].length = 4; },
	];
	let step = 0;
</script>

<output>{#each items as [a, , b, ...r]}<p>{J(a)}|{J(b)}|{J(r)}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
