<script>
	let a = $state(7);
	let b = $state(0);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([5, 6, 2, 3, 1]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 3, t: 'cd' }, { id: 2, t: 'b' }, { id: 4, t: 'x y' }, { id: 5, t: 'q' }]);
	let o = $state({ id: 6, t: 'cd' });
	let tag = $state('div');
	const steps = [
		() => { s = 'q'; f = true; xs = [6, 7, 3, 5, 2]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'x y' }, { id: 1, t: 'cd' }, { id: 5, t: 'q' }, { id: 2, t: 'q' }, { id: 4, t: 'x y' }]; },
		() => { os = [{ id: 9, t: 'n' }, { id: 2, t: 'cd' }, { id: 3, t: 'x y' }, { id: 1, t: 'cd' }, { id: 5, t: 'q' }]; o = { id: 7, t: 'cd' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>n: {s + '!'} / {xs.length % 2 === 0}</div><span>n: {b + 2} / {a + 1 % 2 === 0}</span></output>
<button onclick={() => steps[step++]()}>next</button>
