<script>
	let a = $state(7);
	let b = $state(2);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([6, 1, 3]);
	let os = $state([{ id: 2, t: 'a' }, { id: 6, t: 'b' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { b = 8; s = 'a'; f = false; xs = [7, 8, 6, 1]; os = [{ id: 2, t: 'a' }]; tag = 'svg'; },
		() => { b = 2; f = true; xs = [7]; tag = null; },
		() => { s = 'x y'; f = false; os = []; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><em>e</em>{b}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
