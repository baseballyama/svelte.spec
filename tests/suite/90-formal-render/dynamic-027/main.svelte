<script>
	let a = $state(2);
	let b = $state(5);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([6, 4]);
	let os = $state([{ id: 3, t: 'q' }, { id: 6, t: 'b' }]);
	let o = $state({ id: 2, t: 'b' });
	let tag = $state(null);
	const steps = [
		() => { a = 1; b = 2; s = 'cd'; xs = [6, 4, 7]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'q' }]; o = { id: 7, t: 'b' }; },
		() => { a = 0; f = false; xs = [2, 5, 4]; os = [{ id: 4, t: 'q' }]; tag = 'section'; },
		() => { a = 6; b = 7; xs = [6, 5, 3, 2, 1]; },
		() => { s = 'q'; xs = [5, 6, 3, 2]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'q' }]; o = { id: 6, t: 'q' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}>{b * 2}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
