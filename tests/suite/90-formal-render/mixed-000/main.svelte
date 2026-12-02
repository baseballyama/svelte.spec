<script>
	let a = $state(7);
	let b = $state(8);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 3, t: 'b' }, { id: 4, t: 'x y' }, { id: 1, t: 'q' }, { id: 2, t: 'q' }, { id: 6, t: 'b' }]);
	let o = $state({ id: 8, t: 'cd' });
	let tag = $state('span');
	const steps = [
		() => { b = 6; os = [{ id: 3, t: 'cd' }, { id: 4, t: 'a' }, { id: 1, t: 'q' }]; tag = 'div'; },
		() => { a = 9; b = 1; s = 'b'; f = true; xs = [4]; },
	];
	let step = 0;
</script>

<output><div><div data-s={'m n'}><i>{s + '!'}</i></div><div data-v={f}><em>e</em>{a * 2 > 3}</div></div></output>
<button onclick={() => steps[step++]()}>next</button>
