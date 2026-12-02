<script>
	let a = $state(9);
	let b = $state(4);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 3; b = 7; s = 'cd'; os = [{ id: 1, t: 'a' }, { id: 4, t: 'cd' }, { id: 5, t: 'cd' }, { id: 2, t: 'q' }, { id: 3, t: 'q' }]; },
		() => { b = 0; os = [{ id: 4, t: 'cd' }, { id: 1, t: 'x y' }, { id: 5, t: 'cd' }, { id: 2, t: 'x y' }]; o = { id: 1, t: 'cd' }; tag = null; },
		() => { a = 6; os = [{ id: 4, t: 'b' }, { id: 5, t: 'cd' }, { id: 1, t: 'b' }, { id: 9, t: 'n' }, { id: 2, t: 'a' }]; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><em>e</em>{b % 3}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
