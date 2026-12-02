<script>
	let a = $state(9);
	let b = $state(0);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([2, 5, 6]);
	let os = $state([{ id: 2, t: 'cd' }, { id: 6, t: 'a' }, { id: 1, t: 'q' }, { id: 3, t: 'q' }, { id: 5, t: 'a' }]);
	let o = $state({ id: 8, t: 'x y' });
	let tag = $state('svg');
	const steps = [
		() => { a = 2; b = 4; s = 'q'; f = false; xs = [5, 2]; os = [{ id: 3, t: 'x y' }, { id: 1, t: 'b' }, { id: 2, t: 'cd' }, { id: 6, t: 'a' }]; tag = 'section'; },
		() => { s = 'a'; xs = [8, 7, 5]; os = [{ id: 3, t: 'x y' }]; o = { id: 5, t: 'b' }; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><em>e</em>{s}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
