<script>
	let a = $state(5);
	let b = $state(9);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([4, 1]);
	let os = $state([{ id: 2, t: 'a' }, { id: 6, t: 'cd' }, { id: 4, t: 'x y' }, { id: 3, t: 'cd' }]);
	let o = $state({ id: 2, t: 'q' });
	let tag = $state('section');
	const steps = [
		() => { a = 0; b = 6; xs = [7, 4, 8]; os = [{ id: 6, t: 'q' }, { id: 2, t: 'q' }]; o = { id: 8, t: 'cd' }; tag = 'div'; },
		() => { b = 5; s = 'q'; xs = [7, 4]; os = [{ id: 2, t: 'q' }, { id: 6, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 5, t: 'x y' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(xs.length, 'm n')}</div><div>{@render row(xs.length, 'k')}</div></output>
<button onclick={() => steps[step++]()}>next</button>
