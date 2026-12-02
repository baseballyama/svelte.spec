<script>
	let a = $state(3);
	let b = $state(0);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 3, t: 'b' }, { id: 6, t: 'q' }, { id: 2, t: 'x y' }]);
	let o = $state({ id: 5, t: 'q' });
	let tag = $state(null);
	const steps = [
		() => { a = 9; xs = [5, 4, 6, 1]; os = [{ id: 3, t: 'b' }]; o = null; tag = 'section'; },
		() => { a = 5; b = 1; xs = [5, 6, 7, 4, 8]; os = [{ id: 4, t: 'b' }]; o = { id: 7, t: 'cd' }; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}/{b * 2 > 4 ? 'big' : 'small'}</span>{/snippet}<div>{@render row(b * 2, s)}</div>{#if f}{@render row(a, 'z')}{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
