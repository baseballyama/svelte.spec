<script>
	let a = $state(1);
	let b = $state(0);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([3, 5]);
	let os = $state([{ id: 4, t: 'cd' }, { id: 1, t: 'x y' }]);
	let o = $state({ id: 8, t: 'cd' });
	let tag = $state(null);
	const steps = [
		() => { os = [{ id: 1, t: 'x y' }, { id: 4, t: 'cd' }, { id: 9, t: 'n' }]; o = null; },
		() => { a = 7; b = 8; f = false; xs = [3, 1]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'x y' }, { id: 4, t: 'cd' }]; },
		() => { a = 9; s = 'x y'; os = [{ id: 9, t: 'n' }]; },
		() => { a = 8; b = 7; xs = [3]; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}>{!f}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
