<script>
	let a = $state(5);
	let b = $state(4);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([]);
	let o = $state({ id: 8, t: 'x y' });
	let tag = $state('div');
	const steps = [
		() => { a = 4; b = 7; s = 'x y'; f = true; o = null; tag = null; },
		() => { a = 0; f = false; xs = [3, 1]; os = [{ id: 1, t: 'q' }, { id: 2, t: 'a' }, { id: 3, t: 'b' }, { id: 6, t: 'x y' }, { id: 4, t: 'cd' }]; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><i>{b * 2}</i></svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
