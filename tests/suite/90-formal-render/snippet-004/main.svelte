<script>
	let a = $state(1);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([2, 3, 4, 5]);
	let os = $state([{ id: 5, t: 'a' }, { id: 4, t: 'b' }, { id: 2, t: 'b' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { b = 5; xs = [3, 7, 8, 2, 5, 4]; os = [{ id: 5, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 6, t: 'b' }; tag = 'section'; },
		() => { b = 6; s = 'a'; f = true; xs = [8, 7, 2, 3, 5]; tag = 'div'; },
		() => { a = 7; f = false; xs = [2, 7, 8, 3, 5]; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(b + 1, 'm n')}</div><div>{@render row(a, 'k')}</div></output>
<button onclick={() => steps[step++]()}>next</button>
