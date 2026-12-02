<script>
	let a = $state(4);
	let b = $state(1);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([1, 3, 2]);
	let os = $state([{ id: 2, t: 'x y' }]);
	let o = $state({ id: 9, t: 'q' });
	let tag = $state('section');
	const steps = [
		() => { a = 5; b = 2; s = 'a'; xs = [1, 3, 7, 8]; },
		() => { a = 0; f = true; xs = [8, 1, 7, 3]; os = [{ id: 2, t: 'b' }, { id: 9, t: 'n' }]; o = { id: 3, t: 'b' }; },
		() => { a = 3; f = false; xs = [8, 7]; os = [{ id: 2, t: 'b' }]; o = { id: 3, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div id="k" data-n={xs.length} title={f ? null : 'z'} aria-label="n{a * 2}-{xs.length > 4 ? 'big' : 'small'}"><div><b>{b * 2}</b></div></div></output>
<button onclick={() => steps[step++]()}>next</button>
