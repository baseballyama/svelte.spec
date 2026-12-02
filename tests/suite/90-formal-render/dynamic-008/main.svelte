<script>
	let a = $state(6);
	let b = $state(6);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([5, 2, 1, 3, 6]);
	let os = $state([{ id: 3, t: 'cd' }]);
	let o = $state({ id: 7, t: 'x y' });
	let tag = $state('span');
	const steps = [
		() => { b = 9; xs = [5, 3, 1, 7, 2, 6]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'cd' }]; o = { id: 8, t: 'b' }; },
		() => { a = 4; f = true; xs = [8, 3, 7, 5, 1]; os = [{ id: 9, t: 'cd' }]; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><span>{xs.length}</span></svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
