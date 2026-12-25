<script>
	const J = (v) => JSON.stringify(v);
	let p = $state({ a: 1, b: { c: 2 }, m: 3, z: 4 });
	let k = $state('m');
	const steps = [
		() => { p = Promise.resolve({ b: { c: 5 }, m: 6, a: 7, 'x-y': 8 }); },
		() => { p = { a: 9, b: { c: 10 }, m: 11, y: 12, w: 13 }; },
	];
	let step = 0;
</script>

<output>{#await p}<i>pending</i>{:then { a, b: { c }, 'x-y': d, [k]: e, ...r }}<p>{a}|{c}|{J(d)}|{e}|{J(r)}</p>{:catch error}<b><p>{J(error)}</p></b>{/await}</output>
<button onclick={() => steps[step++]()}>next</button>
