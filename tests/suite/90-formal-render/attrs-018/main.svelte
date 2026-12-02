<script>
	let a = $state(1);
	let b = $state(8);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([5, 2, 1]);
	let os = $state([]);
	let o = $state({ id: 2, t: 'a' });
	let tag = $state(null);
	const steps = [
		() => { a = 7; b = 0; f = false; xs = [7, 5, 8, 2, 1]; os = [{ id: 5, t: 'a' }, { id: 3, t: 'x y' }]; },
		() => { a = 0; xs = [7]; os = [{ id: 1, t: 'a' }, { id: 5, t: 'cd' }]; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div data-n={a} hidden id="k" aria-label="n{b * 2}-{s}"><em>e</em>{a % 3 % 2 === 0}</div></output>
<button onclick={() => steps[step++]()}>next</button>
