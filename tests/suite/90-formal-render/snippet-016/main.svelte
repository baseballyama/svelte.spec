<script>
	let a = $state(3);
	let b = $state(6);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([6, 1]);
	let os = $state([{ id: 4, t: 'b' }, { id: 3, t: 'x y' }, { id: 1, t: 'b' }, { id: 6, t: 'x y' }, { id: 5, t: 'b' }]);
	let o = $state({ id: 9, t: 'x y' });
	let tag = $state('svg');
	const steps = [
		() => { s = 'x y'; f = true; xs = [8, 6, 7]; os = [{ id: 4, t: 'b' }, { id: 3, t: 'x y' }]; o = { id: 7, t: 'cd' }; tag = null; },
		() => { b = 7; s = 'q'; f = false; os = [{ id: 3, t: 'x y' }, { id: 4, t: 'b' }]; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(b + 1, xs.length > 4 ? 'big' : 'small')}</div><div>{@render row(b, 'k')}</div>{#if f}{@render row(a, 'z')}{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
