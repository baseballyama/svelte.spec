<script>
	let a = $state(0);
	let b = $state(3);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([4, 2]);
	let os = $state([{ id: 6, t: 'a' }, { id: 1, t: 'x y' }, { id: 4, t: 'q' }]);
	let o = $state({ id: 3, t: 'a' });
	let tag = $state('svg');
	const steps = [
		() => { a = 3; s = 'x y'; os = [{ id: 6, t: 'cd' }, { id: 9, t: 'n' }]; tag = 'div'; },
		() => { xs = [3]; os = [{ id: 9, t: 'q' }, { id: 6, t: 'a' }]; o = { id: 6, t: 'q' }; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><i>{a % 3 > 5}</i></svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
