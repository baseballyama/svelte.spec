<script>
	let a = $state(0);
	let b = $state(7);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([1, 6, 4]);
	let os = $state([{ id: 3, t: 'x y' }, { id: 1, t: 'q' }, { id: 4, t: 'cd' }, { id: 6, t: 'b' }, { id: 2, t: 'q' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { a = 2; xs = [6, 4, 3]; os = [{ id: 4, t: 'b' }, { id: 6, t: 'q' }, { id: 3, t: 'x y' }, { id: 1, t: 'q' }]; tag = 'div'; },
		() => { b = 1; s = 'b'; xs = [4, 7, 6, 3]; os = [{ id: 3, t: 'x y' }]; tag = 'b'; },
		() => { f = false; xs = [3, 1, 5, 6, 4]; os = [{ id: 3, t: 'x y' }, { id: 9, t: 'n' }]; o = { id: 6, t: 'cd' }; },
	];
	let step = 0;
</script>

<output><div hidden aria-label="n{b}-{s + '!'}"><span>{xs.length}</span></div></output>
<button onclick={() => steps[step++]()}>next</button>
