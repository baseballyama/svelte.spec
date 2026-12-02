<script>
	let a = $state(6);
	let b = $state(9);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([1, 3]);
	let os = $state([{ id: 4, t: 'a' }, { id: 2, t: 'cd' }, { id: 6, t: 'q' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { xs = [3, 1]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'a' }, { id: 2, t: 'q' }, { id: 6, t: 'q' }]; tag = null; },
		() => { a = 8; b = 1; f = true; xs = [1, 3, 7]; os = [{ id: 4, t: 'a' }, { id: 9, t: 'x y' }, { id: 2, t: 'a' }]; o = { id: 8, t: 'q' }; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(xs.length, 'z')}</div><div>{@render row(a, 'k')}</div>{#if f}{@render row(a, 'z')}{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
