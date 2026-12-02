<script>
	let a = $state(7);
	let b = $state(3);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([4, 1, 6, 2]);
	let os = $state([{ id: 2, t: 'x y' }, { id: 6, t: 'cd' }]);
	let o = $state({ id: 8, t: 'a' });
	let tag = $state('svg');
	const steps = [
		() => { b = 9; xs = [4]; os = [{ id: 6, t: 'cd' }, { id: 9, t: 'n' }, { id: 2, t: 'x y' }]; o = { id: 7, t: 'a' }; tag = null; },
		() => { a = 9; xs = [4, 7]; os = [{ id: 6, t: 'b' }, { id: 2, t: 'x y' }, { id: 9, t: 'a' }]; },
		() => { f = false; os = [{ id: 6, t: 'b' }]; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><span>{s}</span></svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
