<script>
	let a = $state(2);
	let b = $state(9);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([5]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 6, t: 'b' }, { id: 3, t: 'a' }, { id: 4, t: 'a' }, { id: 1, t: 'a' }]);
	let o = $state({ id: 7, t: 'b' });
	let tag = $state('b');
	const steps = [
		() => { a = 9; b = 7; s = 'a'; os = [{ id: 6, t: 'b' }, { id: 5, t: 'cd' }]; o = { id: 1, t: 'a' }; tag = 'svg'; },
		() => { s = 'cd'; xs = [7, 5]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'cd' }, { id: 6, t: 'q' }]; o = { id: 5, t: 'b' }; tag = 'span'; },
		() => { b = 6; s = 'x y'; f = false; os = [{ id: 9, t: 'n' }]; tag = null; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(b + 1, s + '!')}</div><div>{@render row(a * 2, 'k')}</div>{#if f}{@render row(a, 'z')}{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
