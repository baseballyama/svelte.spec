<script>
	let a = $state(4);
	let b = $state(2);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([4, 1, 6, 3]);
	let os = $state([{ id: 2, t: 'x y' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { s = 'a'; f = true; xs = [1, 4, 7, 6, 8]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'cd' }]; o = { id: 2, t: 'b' }; },
		() => { a = 7; s = 'b'; os = [{ id: 9, t: 'n' }]; tag = 'span'; },
		() => { f = false; xs = [1, 7, 6, 4]; o = { id: 9, t: 'x y' }; },
		() => { s = 'a'; f = true; xs = [1, 8, 7, 6]; os = [{ id: 9, t: 'x y' }]; o = null; },
	];
	let step = 0;
</script>

<output><div>{#key a % 2}<em>e</em>{a * 2}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
