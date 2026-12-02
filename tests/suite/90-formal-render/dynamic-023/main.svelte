<script>
	let a = $state(9);
	let b = $state(2);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 4, t: 'cd' }, { id: 1, t: 'cd' }, { id: 5, t: 'a' }]);
	let o = $state({ id: 6, t: 'cd' });
	let tag = $state('div');
	const steps = [
		() => { a = 2; b = 4; xs = [1, 3, 2, 6]; tag = 'svg'; },
		() => { a = 1; b = 2; s = 'a'; xs = [2, 3]; os = [{ id: 4, t: 'cd' }]; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><em>e</em>{b + 2}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
