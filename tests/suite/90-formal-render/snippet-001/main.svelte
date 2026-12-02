<script>
	let a = $state(8);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 4, t: 'a' }]);
	let o = $state({ id: 5, t: 'q' });
	let tag = $state('div');
	const steps = [
		() => { b = 3; s = 'q'; os = [{ id: 4, t: 'a' }, { id: 9, t: 'n' }]; o = null; },
		() => { os = [{ id: 4, t: 'a' }]; o = { id: 3, t: 'b' }; tag = 'span'; },
		() => { a = 2; xs = [2]; os = [{ id: 5, t: 'cd' }, { id: 1, t: 'q' }, { id: 6, t: 'a' }, { id: 2, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(a % 3, 'k')}</div></output>
<button onclick={() => steps[step++]()}>next</button>
