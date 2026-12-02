<script>
	let a = $state(5);
	let b = $state(7);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([5, 1, 4, 2]);
	let os = $state([{ id: 3, t: 'b' }, { id: 6, t: 'x y' }]);
	let o = $state({ id: 3, t: 'b' });
	let tag = $state('span');
	const steps = [
		() => { b = 2; s = 'q'; xs = [1, 5, 7]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'b' }, { id: 6, t: 'cd' }]; o = { id: 5, t: 'q' }; },
		() => { b = 4; f = false; xs = [7, 1]; os = [{ id: 9, t: 'cd' }]; tag = 'b'; },
		() => { b = 2; s = 'b'; os = [{ id: 1, t: 'b' }, { id: 4, t: 'a' }, { id: 5, t: 'cd' }]; o = { id: 8, t: 'x y' }; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(a, 'k')}</div><div>{@render row(a, 'k')}</div></output>
<button onclick={() => steps[step++]()}>next</button>
