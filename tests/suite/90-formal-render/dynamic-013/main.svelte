<script>
	let a = $state(6);
	let b = $state(0);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([5]);
	let os = $state([{ id: 2, t: 'cd' }, { id: 6, t: 'b' }, { id: 1, t: 'q' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { s = 'a'; os = [{ id: 4, t: 'a' }, { id: 3, t: 'b' }, { id: 5, t: 'cd' }, { id: 2, t: 'a' }, { id: 6, t: 'b' }]; tag = 'b'; },
		() => { a = 3; b = 5; os = [{ id: 1, t: 'a' }, { id: 6, t: 'x y' }]; },
		() => { f = true; os = [{ id: 9, t: 'n' }, { id: 1, t: 'a' }, { id: 6, t: 'x y' }]; },
		() => { a = 5; s = 'x y'; xs = [7, 5]; os = [{ id: 9, t: 'n' }]; o = { id: 9, t: 'cd' }; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><em>e</em>{xs.length > 4 ? 'big' : 'small'}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
