<script>
	let a = $state(5);
	let b = $state(0);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([1, 3, 6, 2, 5]);
	let os = $state([]);
	let o = $state({ id: 5, t: 'b' });
	let tag = $state('section');
	const steps = [
		() => { a = 6; b = 6; xs = [1, 3, 8, 7, 6]; os = [{ id: 4, t: 'a' }, { id: 6, t: 'b' }, { id: 2, t: 'a' }, { id: 1, t: 'b' }, { id: 5, t: 'q' }]; o = { id: 9, t: 'cd' }; tag = 'b'; },
		() => { b = 2; s = 'a'; xs = [7, 8, 6, 3, 1]; os = [{ id: 2, t: 'a' }, { id: 4, t: 'x y' }, { id: 9, t: 'n' }, { id: 6, t: 'b' }]; o = null; },
		() => { a = 7; xs = [5, 2, 6, 4, 1]; os = [{ id: 2, t: 'a' }, { id: 4, t: 'x y' }]; tag = 'section'; },
		() => { b = 5; s = 'x y'; xs = [5, 3, 1]; os = [{ id: 2, t: 'a' }]; o = { id: 3, t: 'x y' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div>{#if f}{b > 4 ? 'big' : 'small'}{/if}{#key b}<em>e</em>{'m n'}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
