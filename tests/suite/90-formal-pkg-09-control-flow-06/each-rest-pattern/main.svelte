<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([[1, 2, 3, 4], [5]]);
	const steps = [
		() => { items[0].length = 3; },
		() => { items[1].push(6, 7, 8); },
	];
	let step = 0;
</script>

<output>{#each items as [a, ...[b, , c = (console.log(0), a + 1)]]}<p>{a}|{J(b)}|{c}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
