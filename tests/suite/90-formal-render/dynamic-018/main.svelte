<script>
	let a = $state(0);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([4, 1, 5, 3]);
	let os = $state([{ id: 2, t: 'b' }, { id: 4, t: 'x y' }, { id: 1, t: 'cd' }]);
	let o = $state({ id: 2, t: 'x y' });
	let tag = $state('svg');
	const steps = [
		() => { a = 9; b = 4; s = 'b'; xs = [1, 4]; os = [{ id: 3, t: 'cd' }]; o = null; tag = 'span'; },
		() => { a = 1; b = 2; xs = [1, 5, 4, 6, 2]; tag = 'div'; },
		() => { b = 1; s = 'cd'; xs = [3]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'x y' }]; },
		() => { a = 2; s = 'q'; os = [{ id: 9, t: 'n' }, { id: 3, t: 'cd' }]; o = { id: 8, t: 'a' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}>{!f}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
