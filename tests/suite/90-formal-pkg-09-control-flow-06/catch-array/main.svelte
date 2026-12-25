<script>
	const J = (v) => JSON.stringify(v);
	let p = $state(0);
	const steps = [
		() => { p = Promise.reject([1, 2]); },
		() => { p = Promise.reject([]); },
		() => { p = Promise.reject(new Set([3, 4, 5])); },
	];
	let step = 0;
</script>

<output>{#await p}<i>pending</i>{:then v}<p>{J(v)}</p>{:catch [a = (console.log(0), 7), b = (console.log(1), a)]}<b><p>{a}|{b}</p></b>{/await}</output>
<button onclick={() => steps[step++]()}>next</button>
