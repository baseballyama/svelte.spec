<script>
	let a = $state(2);
	let b = $state(2);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { a = 6; b = 7; s = 'x y'; f = false; os = [{ id: 2, t: 'a' }, { id: 1, t: 'a' }, { id: 4, t: 'x y' }]; },
		() => { a = 1; b = 6; f = true; xs = [3, 6, 2, 5]; os = [{ id: 2, t: 'x y' }, { id: 9, t: 'n' }]; o = { id: 8, t: 'cd' }; tag = null; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><em>e</em>{'m n'}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
