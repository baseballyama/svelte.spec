<script>
	let a = $state(5);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([2, 5, 4, 1, 3]);
	let os = $state([{ id: 5, t: 'x y' }]);
	let o = $state({ id: 7, t: 'q' });
	let tag = $state('section');
	const steps = [
		() => { b = 2; s = 'q'; f = false; xs = [2, 8, 4, 5, 7]; o = { id: 6, t: 'cd' }; },
		() => { f = true; xs = [8, 4, 2]; o = null; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}>w{!f}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
