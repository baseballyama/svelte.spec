<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([{ k: { n: 1 } }, { k: { n: 2 }, m: 1 }]);
	const steps = [
		() => { items.reverse(); },
		() => { items.push({ k: { n: 3 } }); },
		() => { items[1].m = 6; },
	];
	let step = 0;
</script>

<output>{#each items as { k: { n }, m: o = (console.log(0), n) } (n + '-' + o)}<p>{n}|{o}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
