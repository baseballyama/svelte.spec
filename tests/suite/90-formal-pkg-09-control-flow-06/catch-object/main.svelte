<script>
	const J = (v) => JSON.stringify(v);
	let p = $state({ v: 'value' });
	const steps = [
		() => { p = Promise.reject({ a: 1, b: [2, 3], c: 4 }); },
		() => { p = Promise.reject({ a: 5, b: [], x: undefined }); },
		() => { p = { v: 'again' }; },
		() => { p = Promise.reject({ b: [6], a: null }); },
	];
	let step = 0;
</script>

<output>{#await p}<i>pending</i>{:then { v }}<p>{v}</p>{:catch { a, b: [b = (console.log(0), a), ...s], ...r }}<b><p>{J(a)}|{J(b)}|{J(s)}|{J(r)}</p></b>{/await}</output>
<button onclick={() => steps[step++]()}>next</button>
