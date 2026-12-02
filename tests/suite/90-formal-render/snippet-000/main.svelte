<script>
	let a = $state(8);
	let b = $state(7);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 5, t: 'a' }, { id: 2, t: 'q' }]);
	let o = $state({ id: 2, t: 'q' });
	let tag = $state('svg');
	const steps = [
		() => { s = 'cd'; os = [{ id: 4, t: 'b' }, { id: 3, t: 'x y' }, { id: 2, t: 'x y' }]; o = { id: 7, t: 'x y' }; },
		() => { a = 9; f = false; xs = [1, 5]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'cd' }]; o = { id: 1, t: 'cd' }; },
		() => { b = 8; xs = [1]; os = [{ id: 9, t: 'q' }, { id: 4, t: 'cd' }]; o = { id: 1, t: 'x y' }; tag = 'span'; },
		() => { a = 6; f = true; xs = [8, 1, 7]; os = [{ id: 9, t: 'q' }]; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}/{b * 2 % 2 === 0}</span>{/snippet}<div>{@render row(a + 1, 'm n')}</div>{#if f}{@render row(a, 'z')}{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
