<script>
	let a = $state(4);
	let b = $state(0);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([3, 6, 5]);
	let os = $state([]);
	let o = $state({ id: 9, t: 'b' });
	let tag = $state('span');
	const steps = [
		() => { a = 3; b = 4; xs = [8, 3, 7, 5, 6]; os = [{ id: 5, t: 'q' }, { id: 4, t: 'b' }, { id: 6, t: 'q' }]; o = { id: 3, t: 'cd' }; tag = 'section'; },
		() => { s = 'cd'; f = false; xs = [7, 3, 8, 5]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'cd' }]; o = null; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><div>{s + '!'}</div></svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
