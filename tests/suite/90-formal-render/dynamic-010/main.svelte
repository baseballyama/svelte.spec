<script>
	let a = $state(8);
	let b = $state(5);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([6, 5, 2, 3]);
	let os = $state([]);
	let o = $state({ id: 3, t: 'q' });
	let tag = $state(null);
	const steps = [
		() => { a = 2; s = 'x y'; xs = [8, 7, 6]; o = null; },
		() => { b = 3; s = 'q'; os = [{ id: 2, t: 'x y' }, { id: 1, t: 'b' }, { id: 4, t: 'a' }, { id: 6, t: 'cd' }]; },
		() => { a = 4; s = 'cd'; xs = [7, 8]; os = [{ id: 1, t: 'b' }, { id: 2, t: 'a' }]; },
		() => { xs = [7]; os = [{ id: 1, t: 'b' }, { id: 9, t: 'n' }, { id: 2, t: 'a' }]; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}>{xs.length}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
