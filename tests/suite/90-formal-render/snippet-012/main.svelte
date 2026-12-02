<script>
	let a = $state(7);
	let b = $state(4);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 3; o = { id: 5, t: 'x y' }; tag = null; },
		() => { a = 1; b = 6; s = 'b'; os = [{ id: 2, t: 'x y' }, { id: 3, t: 'cd' }, { id: 5, t: 'b' }]; o = { id: 9, t: 'x y' }; tag = 'span'; },
		() => { a = 4; xs = [2]; os = [{ id: 3, t: 'cd' }, { id: 2, t: 'x y' }, { id: 5, t: 'b' }]; o = { id: 8, t: 'x y' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(a % 3, xs.length > 4 ? 'big' : 'small')}</div>{#if f}{@render row(a, 'z')}{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
