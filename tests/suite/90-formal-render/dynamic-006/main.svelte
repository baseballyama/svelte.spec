<script>
	let a = $state(9);
	let b = $state(4);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([2, 5, 1, 4]);
	let os = $state([{ id: 2, t: 'b' }, { id: 6, t: 'x y' }, { id: 3, t: 'x y' }, { id: 1, t: 'a' }, { id: 4, t: 'a' }]);
	let o = $state({ id: 4, t: 'q' });
	let tag = $state('svg');
	const steps = [
		() => { a = 2; b = 3; xs = [1]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'b' }, { id: 1, t: 'a' }, { id: 3, t: 'cd' }, { id: 6, t: 'a' }]; o = { id: 9, t: 'a' }; tag = 'section'; },
		() => { a = 5; f = true; xs = [1, 7]; os = [{ id: 9, t: 'q' }, { id: 2, t: 'q' }]; o = { id: 2, t: 'x y' }; },
		() => { a = 6; b = 1; os = [{ id: 9, t: 'x y' }]; o = null; },
		() => { a = 9; xs = [5, 4, 2, 6]; tag = null; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}>{b}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
