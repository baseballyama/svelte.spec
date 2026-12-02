<script>
	let a = $state(9);
	let b = $state(7);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 4, t: 'x y' }]);
	let o = $state({ id: 3, t: 'b' });
	let tag = $state('svg');
	const steps = [
		() => { a = 8; b = 4; f = true; xs = [2]; o = null; },
		() => { b = 8; s = 'b'; },
		() => { s = 'q'; os = [{ id: 4, t: 'x y' }, { id: 6, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 4, t: 'cd' }; },
		() => { s = 'x y'; os = [{ id: 4, t: 'a' }, { id: 6, t: 'a' }, { id: 9, t: 'a' }]; tag = null; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><div><span>{b * 2}</span></div></svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
