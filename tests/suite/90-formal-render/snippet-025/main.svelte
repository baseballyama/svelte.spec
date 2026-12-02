<script>
	let a = $state(3);
	let b = $state(6);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 5, t: 'b' }, { id: 6, t: 'cd' }]);
	let o = $state({ id: 8, t: 'x y' });
	let tag = $state('div');
	const steps = [
		() => { a = 6; xs = [3, 1, 6, 5]; os = [{ id: 6, t: 'a' }, { id: 5, t: 'q' }, { id: 3, t: 'cd' }, { id: 1, t: 'cd' }]; o = { id: 3, t: 'q' }; tag = 'section'; },
		() => { a = 5; b = 9; f = true; xs = [4, 1, 5, 3]; os = [{ id: 3, t: 'b' }, { id: 6, t: 'q' }, { id: 5, t: 'cd' }]; o = { id: 8, t: 'cd' }; },
		() => { b = 2; s = 'q'; xs = [4, 7]; os = [{ id: 3, t: 'b' }, { id: 9, t: 'n' }, { id: 5, t: 'q' }, { id: 6, t: 'cd' }]; o = null; },
		() => { a = 7; b = 9; s = 'cd'; xs = [5, 4]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'x y' }, { id: 6, t: 'cd' }, { id: 3, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}/{!f}</span>{/snippet}<div>{@render row(a, s + '!')}</div><div>{@render row(a, 'k')}</div></output>
<button onclick={() => steps[step++]()}>next</button>
