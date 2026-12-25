<script>
	const J = (v) => JSON.stringify(v);
	let p = $state([1, 2, { b: 3 }, 4, 5]);
	const steps = [
		() => { p = Promise.resolve([6]); },
		() => { p = new Set([7, 8, undefined, 9]); },
	];
	let step = 0;
</script>

<output>{#await p}<i>pending</i>{:then [a, , { b } = (console.log(0), { b: a }), ...r]}<p>{a}|{b}|{J(r)}</p>{:catch error}<b><p>{J(error)}</p></b>{/await}</output>
<button onclick={() => steps[step++]()}>next</button>
