<script>
	let a = $state(1);
	let b = $state(7);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([2]);
	let os = $state([{ id: 3, t: 'a' }]);
	let o = $state({ id: 9, t: 'x y' });
	let tag = $state(null);
	const steps = [
		() => { a = 2; s = 'cd'; f = true; tag = 'b'; },
		() => { a = 6; xs = [5, 6, 4, 3]; o = null; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><div data-v={s}><i>{a + 2}</i></div></svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
