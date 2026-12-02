<script>
	let a = $state(0);
	let b = $state(0);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([5, 6, 2, 1]);
	let os = $state([{ id: 2, t: 'q' }, { id: 4, t: 'q' }, { id: 5, t: 'q' }, { id: 6, t: 'q' }]);
	let o = $state({ id: 5, t: 'q' });
	let tag = $state('section');
	const steps = [
		() => { a = 8; s = 'b'; os = [{ id: 4, t: 'b' }, { id: 2, t: 'x y' }]; o = { id: 1, t: 'q' }; },
		() => { b = 4; xs = [2, 5, 6]; os = [{ id: 4, t: 'b' }]; o = { id: 7, t: 'q' }; tag = 'svg'; },
		() => { b = 5; f = true; os = [{ id: 9, t: 'n' }, { id: 4, t: 'b' }]; o = null; },
		() => { b = 4; s = 'q'; f = false; os = [{ id: 9, t: 'cd' }]; tag = 'b'; },
	];
	let step = 0;
</script>

<output><span class={f ? null : 'p'} class:big={b > 3}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
