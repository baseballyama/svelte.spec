<script>
	let a = $state(3);
	let b = $state(4);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([3, 4, 6, 2, 1]);
	let os = $state([{ id: 2, t: 'q' }, { id: 4, t: 'x y' }, { id: 3, t: 'b' }, { id: 5, t: 'a' }, { id: 1, t: 'a' }]);
	let o = $state({ id: 6, t: 'q' });
	let tag = $state('div');
	const steps = [
		() => { a = 2; xs = [1, 6, 4, 2, 3]; os = []; o = { id: 7, t: 'cd' }; tag = 'svg'; },
		() => { s = 'cd'; xs = [3, 4, 5, 1, 2]; os = [{ id: 6, t: 'cd' }, { id: 2, t: 'x y' }, { id: 1, t: 'cd' }]; o = null; },
	];
	let step = 0;
</script>

<output><span>{xs.length} / {a * 2}</span><span>{b % 3}</span>{f ? null : b * 2}</output>
<button onclick={() => steps[step++]()}>next</button>
