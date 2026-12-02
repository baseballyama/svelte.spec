<script>
	let a = $state(5);
	let b = $state(2);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([2, 5]);
	let os = $state([{ id: 5, t: 'x y' }, { id: 2, t: 'cd' }, { id: 3, t: 'cd' }, { id: 6, t: 'a' }]);
	let o = $state({ id: 5, t: 'b' });
	let tag = $state('b');
	const steps = [
		() => { a = 0; s = 'cd'; xs = [2, 7]; os = [{ id: 2, t: 'cd' }, { id: 5, t: 'x y' }, { id: 3, t: 'cd' }]; o = { id: 4, t: 'cd' }; tag = 'div'; },
		() => { a = 3; xs = [5, 3]; os = [{ id: 2, t: 'cd' }, { id: 3, t: 'a' }, { id: 5, t: 'cd' }]; o = null; },
		() => { xs = [1, 3]; os = [{ id: 3, t: 'a' }, { id: 2, t: 'cd' }, { id: 9, t: 'n' }]; tag = 'b'; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(a % 3, 'z')}</div>{#if f}{@render row(a, 'z')}{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
