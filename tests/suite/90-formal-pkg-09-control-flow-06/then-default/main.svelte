<script>
	const J = (v) => JSON.stringify(v);
	let p = $state({ n: 'x' });
	let n = $state('outer');
	const steps = [
		() => { p = Promise.resolve({ a: null, b: 0, n: 'y', m: false }); },
		() => { p = Promise.resolve({ a: 5, n: 'z' }); },
	];
	let step = 0;
</script>

<output>{#await p}<i>pending</i>{:then { a = (console.log(0), 1), b = (console.log(1), a + 1), n, m = (console.log(2), n) }}<p>{J(a)}|{J(b)}|{n}|{J(m)}</p>{:catch error}<b><p>{J(error)}</p></b>{/await}</output>
<button onclick={() => steps[step++]()}>next</button>
