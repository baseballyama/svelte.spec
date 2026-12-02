<script>
	let a = $state(7);
	let b = $state(4);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([5, 1, 4]);
	let os = $state([]);
	let o = $state({ id: 5, t: 'x y' });
	let tag = $state('svg');
	const steps = [
		() => { a = 4; b = 5; s = 'x y'; xs = [8, 1, 5, 7]; os = [{ id: 3, t: 'a' }, { id: 5, t: 'x y' }, { id: 1, t: 'b' }, { id: 2, t: 'q' }, { id: 6, t: 'q' }]; o = null; tag = 'div'; },
		() => { a = 2; s = 'q'; f = true; xs = [8, 7, 1]; os = [{ id: 3, t: 'q' }, { id: 2, t: 'a' }, { id: 5, t: 'a' }, { id: 4, t: 'q' }]; tag = 'b'; },
		() => { s = 'a'; os = [{ id: 2, t: 'x y' }, { id: 5, t: 'q' }, { id: 9, t: 'n' }, { id: 3, t: 'q' }]; o = { id: 5, t: 'b' }; },
		() => { b = 1; xs = [6]; os = [{ id: 2, t: 'b' }]; o = { id: 2, t: 'x y' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div>{#key f}<div data-v={'m n'}><i>{a + 2}</i></div>{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
