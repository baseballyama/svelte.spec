<script>
	let a = $state(4);
	let b = $state(1);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([6, 1]);
	let os = $state([{ id: 1, t: 'q' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { b = 4; s = 'cd'; f = false; os = [{ id: 1, t: 'x y' }, { id: 9, t: 'n' }]; o = { id: 5, t: 'b' }; },
		() => { a = 3; s = 'b'; o = null; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><div>{s + '!'}</div></svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
