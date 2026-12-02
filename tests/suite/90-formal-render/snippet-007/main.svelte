<script>
	let a = $state(7);
	let b = $state(6);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([5, 1, 2, 4, 3]);
	let os = $state([{ id: 1, t: 'x y' }, { id: 3, t: 'a' }, { id: 2, t: 'b' }, { id: 4, t: 'x y' }]);
	let o = $state({ id: 4, t: 'cd' });
	let tag = $state('svg');
	const steps = [
		() => { a = 0; f = false; xs = [5, 7, 4, 3, 2, 8, 1]; os = [{ id: 3, t: 'q' }, { id: 1, t: 'x y' }, { id: 2, t: 'a' }]; o = { id: 8, t: 'b' }; tag = 'span'; },
		() => { a = 2; b = 7; xs = [5, 7, 8, 2, 4, 3]; os = [{ id: 3, t: 'q' }, { id: 9, t: 'n' }]; o = null; },
		() => { a = 3; xs = [8, 7, 4, 2, 5, 3]; os = [{ id: 3, t: 'b' }, { id: 9, t: 'n' }]; o = { id: 5, t: 'x y' }; },
		() => { a = 0; f = true; xs = [2, 8, 4, 7]; os = [{ id: 3, t: 'b' }]; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}/{!f}</span>{/snippet}<div>{@render row(a % 3, s)}</div><div>{@render row(xs.length, 'k')}</div>{#if f}{@render row(a, 'z')}{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
