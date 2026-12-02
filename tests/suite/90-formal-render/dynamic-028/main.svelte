<script>
	let a = $state(0);
	let b = $state(2);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([6]);
	let os = $state([{ id: 2, t: 'x y' }, { id: 4, t: 'cd' }, { id: 1, t: 'cd' }]);
	let o = $state({ id: 7, t: 'a' });
	let tag = $state('section');
	const steps = [
		() => { a = 1; b = 3; s = 'q'; f = false; xs = [7, 6]; os = [{ id: 2, t: 'q' }]; o = { id: 2, t: 'a' }; },
		() => { s = 'cd'; os = [{ id: 9, t: 'n' }, { id: 2, t: 'x y' }]; o = { id: 4, t: 'b' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><span>{a > 4 ? 'big' : 'small'}</span></svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
