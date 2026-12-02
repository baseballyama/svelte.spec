<script>
	let a = $state(3);
	let b = $state(3);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([4, 5, 2, 6, 3]);
	let os = $state([{ id: 4, t: 'q' }, { id: 2, t: 'q' }, { id: 5, t: 'cd' }, { id: 3, t: 'b' }]);
	let o = $state({ id: 1, t: 'b' });
	let tag = $state('div');
	const steps = [
		() => { b = 8; s = 'q'; f = false; xs = [2, 3, 8, 6, 4, 7, 5]; os = [{ id: 5, t: 'a' }, { id: 6, t: 'a' }, { id: 3, t: 'a' }, { id: 1, t: 'q' }, { id: 2, t: 'q' }]; o = { id: 2, t: 'a' }; },
		() => { a = 4; xs = [7, 8, 2]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'a' }, { id: 5, t: 'q' }, { id: 6, t: 'a' }]; o = { id: 3, t: 'cd' }; tag = null; },
		() => { a = 3; b = 6; s = 'cd'; xs = [7, 8]; os = [{ id: 3, t: 'q' }, { id: 5, t: 'a' }, { id: 6, t: 'b' }, { id: 9, t: 'n' }]; o = { id: 4, t: 'q' }; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(a * 2, s + '!')}</div><div>{@render row(a, 'k')}</div>{#if f}{@render row(a, 'z')}{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
