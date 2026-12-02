<script>
	let a = $state(7);
	let b = $state(2);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([4]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 2, t: 'q' }, { id: 5, t: 'b' }, { id: 6, t: 'cd' }, { id: 4, t: 'b' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { b = 7; f = true; os = [{ id: 2, t: 'q' }, { id: 1, t: 'cd' }]; o = { id: 5, t: 'x y' }; },
		() => { a = 9; s = 'x y'; xs = [7, 4]; os = [{ id: 3, t: 'cd' }]; o = null; },
		() => { a = 5; b = 5; os = [{ id: 3, t: 'cd' }, { id: 9, t: 'n' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div title={f ? null : xs.length > 4 ? 'big' : 'small'} aria-label="n{a}-{s}" data-n={a * 2} hidden>y z{a * 2}</div></output>
<button onclick={() => steps[step++]()}>next</button>
