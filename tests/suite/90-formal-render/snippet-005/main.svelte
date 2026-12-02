<script>
	let a = $state(9);
	let b = $state(6);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 4, t: 'a' }, { id: 5, t: 'x y' }]);
	let o = $state({ id: 5, t: 'b' });
	let tag = $state('div');
	const steps = [
		() => { a = 2; s = 'cd'; xs = [6]; os = [{ id: 4, t: 'a' }, { id: 5, t: 'a' }]; tag = 'svg'; },
		() => { a = 5; xs = [6, 7, 8]; os = [{ id: 5, t: 'a' }, { id: 4, t: 'a' }]; o = { id: 3, t: 'q' }; },
		() => { a = 2; b = 1; s = 'x y'; xs = [8, 6, 7]; tag = null; },
		() => { b = 8; xs = [8, 6]; os = []; tag = 'div'; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(a + 3, s + '!')}</div><div>{@render row(a * 2, 'k')}</div></output>
<button onclick={() => steps[step++]()}>next</button>
