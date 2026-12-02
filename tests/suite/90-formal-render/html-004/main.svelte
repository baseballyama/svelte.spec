<script>
	let a = $state(2);
	let b = $state(5);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([3, 6, 4, 2]);
	let os = $state([{ id: 6, t: 'b' }]);
	let o = $state({ id: 8, t: 'b' });
	let tag = $state('b');
	const steps = [
		() => { xs = [5, 6, 3, 4, 1]; os = [{ id: 6, t: 'a' }, { id: 5, t: 'a' }, { id: 4, t: 'a' }, { id: 3, t: 'x y' }, { id: 1, t: 'x y' }]; tag = 'svg'; },
		() => { b = 8; xs = [3, 2, 4, 1]; os = [{ id: 6, t: 'a' }, { id: 5, t: 'b' }, { id: 3, t: 'x y' }, { id: 4, t: 'a' }]; o = { id: 9, t: 'b' }; tag = null; },
		() => { xs = [8, 7, 2, 3]; o = { id: 9, t: 'cd' }; tag = 'b'; },
		() => { a = 1; b = 5; xs = [8, 3, 7, 2]; os = [{ id: 5, t: 'a' }, { id: 6, t: 'a' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div>{@html a}</div></output>
<button onclick={() => steps[step++]()}>next</button>
