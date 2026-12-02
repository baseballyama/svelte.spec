<script>
	let a = $state(3);
	let b = $state(7);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([2]);
	let os = $state([{ id: 2, t: 'x y' }, { id: 4, t: 'b' }]);
	let o = $state({ id: 2, t: 'cd' });
	let tag = $state('div');
	const steps = [
		() => { a = 4; b = 9; f = true; xs = [8, 2, 7]; os = [{ id: 2, t: 'q' }, { id: 4, t: 'b' }]; o = null; tag = 'span'; },
		() => { a = 0; b = 4; s = 'cd'; f = false; xs = [7, 8]; os = [{ id: 2, t: 'q' }, { id: 9, t: 'n' }, { id: 4, t: 'cd' }]; tag = 'b'; },
		() => { b = 3; s = 'b'; f = true; os = [{ id: 9, t: 'n' }, { id: 4, t: 'cd' }, { id: 2, t: 'q' }]; },
		() => { b = 7; s = 'a'; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><b>{b + 2 % 2 === 0}</b></svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
