<script>
	let a = $state(0);
	let b = $state(8);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([1]);
	let os = $state([]);
	let o = $state({ id: 6, t: 'b' });
	let tag = $state('b');
	const steps = [
		() => { a = 4; xs = [1, 3, 2, 5]; os = [{ id: 6, t: 'x y' }]; o = { id: 6, t: 'x y' }; tag = null; },
		() => { b = 9; s = 'b'; f = true; xs = [5, 2, 1, 3]; },
		() => { xs = [7, 1, 5, 3, 2]; os = [{ id: 6, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 4, t: 'a' }; tag = 'span'; },
		() => { a = 7; b = 6; s = 'q'; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(a % 3, 'm n')}</div><div>{@render row(b, 'k')}</div></output>
<button onclick={() => steps[step++]()}>next</button>
