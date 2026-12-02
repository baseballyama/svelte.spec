<script>
	let a = $state(3);
	let b = $state(5);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 3, t: 'q' }, { id: 1, t: 'q' }, { id: 5, t: 'cd' }]);
	let o = $state({ id: 2, t: 'b' });
	let tag = $state('svg');
	const steps = [
		() => { a = 6; s = 'q'; f = true; os = [{ id: 1, t: 'q' }, { id: 3, t: 'cd' }]; o = null; },
		() => { a = 1; b = 6; os = [{ id: 1, t: 'q' }, { id: 3, t: 'b' }]; tag = 'span'; },
		() => { a = 7; s = 'a'; os = [{ id: 1, t: 'b' }, { id: 3, t: 'a' }]; tag = null; },
		() => { b = 9; s = 'q'; f = false; xs = [2, 6, 5, 4, 3]; o = { id: 2, t: 'cd' }; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}/{s + '!'}</span>{/snippet}<div>{@render row(a + 3, 'm n')}</div><div>{@render row(b % 3, 'k')}</div>{#if f}{@render row(a, 'z')}{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
