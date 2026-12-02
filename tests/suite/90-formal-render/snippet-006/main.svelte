<script>
	let a = $state(5);
	let b = $state(7);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([5, 4, 1, 2, 6]);
	let os = $state([]);
	let o = $state({ id: 4, t: 'x y' });
	let tag = $state('svg');
	const steps = [
		() => { a = 9; xs = [7, 8, 5]; os = [{ id: 5, t: 'q' }]; },
		() => { b = 0; s = 'b'; xs = [5, 7, 8]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'q' }]; o = { id: 7, t: 'q' }; tag = null; },
		() => { os = [{ id: 9, t: 'a' }, { id: 5, t: 'q' }]; o = { id: 3, t: 'q' }; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}/{b + 2}</span>{/snippet}<div>{@render row(b, s + '!')}</div><div>{@render row(xs.length, 'k')}</div>{#if f}{@render row(a, 'z')}{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
