<script>
	let a = $state(2);
	let b = $state(3);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([2, 5, 1, 3, 6]);
	let os = $state([{ id: 4, t: 'b' }, { id: 6, t: 'q' }, { id: 2, t: 'cd' }, { id: 1, t: 'x y' }, { id: 3, t: 'q' }]);
	let o = $state({ id: 7, t: 'a' });
	let tag = $state(null);
	const steps = [
		() => { xs = [8, 7, 6, 2, 1, 3, 5]; os = [{ id: 3, t: 'q' }, { id: 1, t: 'x y' }, { id: 4, t: 'b' }, { id: 6, t: 'q' }, { id: 2, t: 'a' }]; o = null; tag = 'span'; },
		() => { a = 3; f = true; xs = [8, 1, 7, 6, 2]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'q' }]; tag = 'svg'; },
		() => { s = 'b'; xs = [7, 2, 8, 6, 1]; os = [{ id: 9, t: 'n' }]; tag = 'span'; },
		() => { b = 2; f = false; xs = [7, 2, 8]; o = { id: 9, t: 'a' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><em>e</em>{a % 3 % 2 === 0}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
