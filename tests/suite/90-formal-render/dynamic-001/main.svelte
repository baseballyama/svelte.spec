<script>
	let a = $state(0);
	let b = $state(2);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([4, 1, 6]);
	let os = $state([{ id: 6, t: 'x y' }]);
	let o = $state({ id: 9, t: 'a' });
	let tag = $state(null);
	const steps = [
		() => { s = 'b'; xs = [4, 6, 1]; os = []; tag = 'span'; },
		() => { b = 3; xs = [4, 6, 7, 1]; os = [{ id: 2, t: 'a' }, { id: 5, t: 'b' }, { id: 3, t: 'q' }, { id: 4, t: 'q' }]; o = null; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}>y z{!f}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
