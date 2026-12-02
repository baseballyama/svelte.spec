<script>
	let a = $state(4);
	let b = $state(7);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([4, 3, 6]);
	let os = $state([]);
	let o = $state({ id: 1, t: 'b' });
	let tag = $state('b');
	const steps = [
		() => { a = 0; b = 5; s = 'b'; f = true; xs = [4, 3, 7, 6, 8]; os = [{ id: 1, t: 'a' }, { id: 6, t: 'b' }]; tag = 'section'; },
		() => { b = 3; xs = []; os = [{ id: 1, t: 'a' }, { id: 6, t: 'cd' }]; tag = 'div'; },
		() => { b = 9; s = 'cd'; xs = [6, 1]; os = [{ id: 1, t: 'cd' }, { id: 9, t: 'n' }]; tag = 'svg'; },
		() => { b = 8; s = 'a'; f = false; xs = [3, 6, 4]; os = [{ id: 9, t: 'q' }, { id: 1, t: 'cd' }]; o = null; },
	];
	let step = 0;
</script>

<output><div>{s + '!'} / {xs.length}</div><div>{f}</div><span>n: {b * 2 > 4 ? 'big' : 'small'}</span>{f ? null : b}</output>
<button onclick={() => steps[step++]()}>next</button>
