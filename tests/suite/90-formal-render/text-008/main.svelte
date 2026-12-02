<script>
	let a = $state(7);
	let b = $state(2);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([4, 5, 6]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 1, t: 'a' }, { id: 4, t: 'x y' }, { id: 3, t: 'a' }]);
	let o = $state({ id: 6, t: 'cd' });
	let tag = $state(null);
	const steps = [
		() => { xs = [5, 8, 4, 7, 6]; os = [{ id: 1, t: 'a' }, { id: 5, t: 'q' }]; tag = 'b'; },
		() => { a = 8; s = 'a'; xs = [5, 7, 8, 4]; os = [{ id: 1, t: 'a' }]; tag = 'section'; },
		() => { a = 6; xs = [5, 7, 8]; os = [{ id: 1, t: 'cd' }]; tag = null; },
		() => { s = 'q'; xs = [7, 5]; o = null; },
	];
	let step = 0;
</script>

<output><div>{b}</div><span>n: {'k'}</span></output>
<button onclick={() => steps[step++]()}>next</button>
