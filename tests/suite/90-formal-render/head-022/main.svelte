<script>
	let a = $state(0);
	let b = $state(5);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([6, 3, 5, 4]);
	let os = $state([{ id: 3, t: 'cd' }, { id: 4, t: 'q' }, { id: 6, t: 'b' }, { id: 1, t: 'cd' }, { id: 2, t: 'q' }]);
	let o = $state({ id: 6, t: 'q' });
	let tag = $state(null);
	const steps = [
		() => { b = 3; s = 'cd'; xs = [5, 3, 7, 6]; os = [{ id: 5, t: 'q' }, { id: 3, t: 'cd' }]; o = null; },
		() => { a = 9; f = false; xs = [7, 3, 6, 5]; os = [{ id: 3, t: 'cd' }, { id: 5, t: 'cd' }, { id: 9, t: 'n' }]; tag = 'div'; },
		() => { a = 0; b = 7; s = 'q'; xs = [3, 7, 6, 5]; os = [{ id: 5, t: 'a' }, { id: 6, t: 'cd' }, { id: 4, t: 'b' }, { id: 2, t: 'x y' }, { id: 1, t: 'x y' }]; },
		() => { a = 8; s = 'x y'; xs = [1, 5, 2, 4, 3]; os = [{ id: 4, t: 'b' }, { id: 6, t: 'cd' }, { id: 9, t: 'n' }, { id: 5, t: 'a' }]; },
	];
	let step = 0;
</script>

<svelte:head><meta data-gen="x" name="g" content={s} />{#if f}<meta data-gen="x" name="h" content="on" />{/if}</svelte:head>
<output>x{b + 3 > 4}</output>
<button onclick={() => steps[step++]()}>next</button>
