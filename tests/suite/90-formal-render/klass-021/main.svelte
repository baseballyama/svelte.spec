<script>
	let a = $state(1);
	let b = $state(9);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([1, 3, 6, 2, 5]);
	let os = $state([{ id: 5, t: 'q' }, { id: 6, t: 'q' }, { id: 1, t: 'b' }]);
	let o = $state({ id: 2, t: 'b' });
	let tag = $state('section');
	const steps = [
		() => { s = 'a'; xs = [1, 3]; os = [{ id: 3, t: 'a' }, { id: 6, t: 'x y' }, { id: 4, t: 'x y' }]; },
		() => { a = 3; b = 2; s = 'cd'; xs = [1]; os = [{ id: 6, t: 'x y' }, { id: 3, t: 'a' }]; o = { id: 9, t: 'x y' }; },
		() => { a = 1; os = [{ id: 3, t: 'a' }, { id: 9, t: 'n' }, { id: 6, t: 'x y' }]; tag = 'span'; },
		() => { xs = [4, 3, 1]; os = [{ id: 3, t: 'b' }, { id: 9, t: 'n' }, { id: 6, t: 'x y' }]; o = { id: 8, t: 'x y' }; tag = null; },
	];
	let step = 0;
</script>

<output><span class={['z', f && 'on', { big: a > 4, small: a < 5 }]} class:big={f} class:z={xs.length % 2 === 0}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
