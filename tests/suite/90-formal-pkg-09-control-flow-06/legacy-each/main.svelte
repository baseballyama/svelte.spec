<script>
	const J = (v) => JSON.stringify(v);
	let items = [{ p: [1] }, { a: 2, p: [3, 4], q: 5 }];
	let n = 'n';
	const steps = [
		() => { items[0].a = 6; },
		() => { items[0].p = [7]; },
		() => { n = 8; },
		() => { items = [{ p: [] }, ...items]; },
		() => { items[2].q = 9; },
	];
	let step = 0;
</script>

<output>{#each items as { a = (console.log(0), n), p: [b, c = (console.log(1), a)], ...r }}<p>{a}|{b}|{c}|{J(r)}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
