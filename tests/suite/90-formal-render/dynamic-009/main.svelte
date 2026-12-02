<script>
	let a = $state(4);
	let b = $state(4);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([5]);
	let os = $state([{ id: 3, t: 'a' }, { id: 5, t: 'a' }, { id: 1, t: 'a' }, { id: 6, t: 'x y' }]);
	let o = $state({ id: 2, t: 'cd' });
	let tag = $state('span');
	const steps = [
		() => { xs = [8, 5, 7]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'a' }, { id: 5, t: 'a' }, { id: 3, t: 'a' }]; o = { id: 4, t: 'b' }; },
		() => { a = 0; s = 'a'; xs = [3, 5, 6]; os = [{ id: 9, t: 'cd' }, { id: 5, t: 'a' }, { id: 1, t: 'q' }]; o = null; },
		() => { a = 6; b = 3; s = 'x y'; xs = []; os = [{ id: 9, t: 'a' }]; tag = 'b'; },
		() => { a = 9; xs = [6, 2]; os = [{ id: 9, t: 'b' }]; o = { id: 5, t: 'x y' }; tag = null; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><em>e</em>{xs.length % 2 === 0}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
