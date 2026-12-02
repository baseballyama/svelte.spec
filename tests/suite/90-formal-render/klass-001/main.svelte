<script>
	let a = $state(9);
	let b = $state(9);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([4, 6, 3, 5]);
	let os = $state([{ id: 4, t: 'b' }, { id: 2, t: 'b' }, { id: 5, t: 'b' }]);
	let o = $state({ id: 3, t: 'x y' });
	let tag = $state('span');
	const steps = [
		() => { b = 8; s = 'q'; xs = [8, 7, 4]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'b' }, { id: 2, t: 'b' }, { id: 5, t: 'b' }]; o = { id: 7, t: 'x y' }; },
		() => { a = 4; f = false; os = [{ id: 6, t: 'b' }, { id: 5, t: 'x y' }, { id: 1, t: 'x y' }, { id: 3, t: 'cd' }, { id: 4, t: 'b' }]; o = { id: 2, t: 'a' }; },
		() => { b = 5; s = 'b'; o = { id: 9, t: 'q' }; },
		() => { f = true; xs = [8, 7]; os = [{ id: 6, t: 'b' }, { id: 9, t: 'n' }, { id: 5, t: 'x y' }]; o = null; tag = null; },
	];
	let step = 0;
</script>

<output><span class={[s, f && 'on', { big: a > 4, small: a < 5 }]} class:on={f} class:z={f}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
