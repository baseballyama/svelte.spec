<script>
	let a = $state(4);
	let b = $state(9);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([2, 4, 6]);
	let os = $state([{ id: 3, t: 'a' }, { id: 2, t: 'a' }, { id: 4, t: 'cd' }]);
	let o = $state({ id: 1, t: 'a' });
	let tag = $state('span');
	const steps = [
		() => { xs = [7, 2]; os = [{ id: 4, t: 'cd' }, { id: 9, t: 'n' }, { id: 2, t: 'cd' }, { id: 3, t: 'a' }]; tag = 'b'; },
		() => { b = 8; s = 'q'; xs = [8, 7]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'a' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}>{s}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
