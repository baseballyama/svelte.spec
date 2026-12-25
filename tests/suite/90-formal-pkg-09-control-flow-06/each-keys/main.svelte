<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([{ 'x-y': 'a', 3: 'b', m: 'c', m1: 'd', n: 'e' }]);
	let k = $state('m');
	const steps = [
		() => { k = 'n'; },
		() => { items[0].n1 = 5; },
		() => { items[0][3] = 6; },
		() => { k = 3; },
	];
	let step = 0;
</script>

<output>{#each items as { 'x-y': a, 3: b, [k]: c, [k + 1]: d }}<p>{a}|{b}|{J(c)}|{J(d)}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
