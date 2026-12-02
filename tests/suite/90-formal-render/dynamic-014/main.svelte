<script>
	let a = $state(8);
	let b = $state(2);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([2, 5, 4]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 4; b = 4; s = 'x y'; xs = [7, 2]; o = { id: 4, t: 'b' }; tag = null; },
		() => { os = [{ id: 3, t: 'b' }, { id: 6, t: 'x y' }, { id: 1, t: 'cd' }]; o = null; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><div>w{s + '!'}</div></svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
