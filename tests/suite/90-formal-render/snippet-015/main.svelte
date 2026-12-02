<script>
	let a = $state(3);
	let b = $state(7);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([2, 1, 5, 3, 6]);
	let os = $state([{ id: 2, t: 'x y' }, { id: 3, t: 'a' }, { id: 1, t: 'q' }]);
	let o = $state({ id: 8, t: 'a' });
	let tag = $state('span');
	const steps = [
		() => { b = 4; f = true; xs = [7, 1, 5, 8, 6, 2, 3]; os = [{ id: 2, t: 'x y' }]; o = null; tag = 'svg'; },
		() => { f = false; xs = [3]; os = [{ id: 2, t: 'x y' }, { id: 9, t: 'n' }]; tag = null; },
		() => { a = 4; f = true; xs = [8, 3, 7]; os = [{ id: 3, t: 'a' }]; o = { id: 3, t: 'b' }; },
		() => { a = 2; b = 2; f = false; os = [{ id: 9, t: 'n' }, { id: 3, t: 'a' }]; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(b * 2, s)}</div><div>{@render row(b * 2, 'k')}</div>{#if f}{@render row(a, 'z')}{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
