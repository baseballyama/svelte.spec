<script>
	let a = $state(0);
	let b = $state(7);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([1]);
	let os = $state([{ id: 1, t: 'q' }, { id: 2, t: 'a' }, { id: 4, t: 'q' }, { id: 3, t: 'cd' }]);
	let o = $state({ id: 1, t: 'cd' });
	let tag = $state('section');
	const steps = [
		() => { a = 4; b = 0; xs = [1, 7]; os = [{ id: 3, t: 'cd' }, { id: 4, t: 'q' }, { id: 1, t: 'q' }, { id: 2, t: 'a' }]; tag = null; },
		() => { a = 3; xs = [7, 1, 8]; os = [{ id: 3, t: 'q' }, { id: 4, t: 'x y' }, { id: 9, t: 'n' }]; o = null; },
		() => { b = 6; s = 'x y'; xs = [1, 7]; os = [{ id: 3, t: 'q' }, { id: 9, t: 'b' }, { id: 4, t: 'x y' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div aria-label="n{a + 3}-{s + '!'}" title={f ? null : s + '!'} data-n={b}><span>{!f}</span></div></output>
<button onclick={() => steps[step++]()}>next</button>
