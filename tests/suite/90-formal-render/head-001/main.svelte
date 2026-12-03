<script>
	let a = $state(6);
	let b = $state(4);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([4, 1, 5]);
	let os = $state([{ id: 5, t: 'q' }, { id: 6, t: 'q' }, { id: 1, t: 'x y' }, { id: 4, t: 'a' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { b = 0; xs = [7, 4, 5, 1]; os = [{ id: 5, t: 'cd' }]; o = { id: 5, t: 'x y' }; },
		() => { s = 'b'; xs = [2, 1, 4, 6, 5]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'cd' }]; tag = 'svg'; },
	];
	let step = 0;
</script>

<svelte:head><meta data-gen="x" name="g" content={s + '!'} />{#if f}<meta data-gen="x" name="h" content="on" />{/if}</svelte:head>
<output><div data-v={b % 3 % 2 === 0}>{a + 3 > 4 ? 'big' : 'small'}</div></output>
<button onclick={() => steps[step++]()}>next</button>
