<script>
	let a = $state(6);
	let b = $state(7);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([3, 4, 5, 1]);
	let os = $state([{ id: 2, t: 'cd' }, { id: 4, t: 'cd' }, { id: 1, t: 'b' }]);
	let o = $state({ id: 2, t: 'q' });
	let tag = $state('span');
	const steps = [
		() => { b = 8; xs = [4, 1, 3, 5]; },
		() => { b = 5; s = 'x y'; xs = [7, 8, 4]; os = [{ id: 2, t: 'a' }, { id: 1, t: 'b' }, { id: 9, t: 'n' }, { id: 4, t: 'a' }]; o = null; tag = 'b'; },
		() => { a = 7; b = 9; f = true; os = [{ id: 2, t: 'b' }, { id: 9, t: 'n' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}>{b * 2}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
