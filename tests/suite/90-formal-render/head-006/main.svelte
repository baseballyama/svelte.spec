<script>
	let a = $state(8);
	let b = $state(7);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 4, t: 'b' }, { id: 2, t: 'b' }, { id: 1, t: 'cd' }, { id: 5, t: 'b' }]);
	let o = $state({ id: 3, t: 'cd' });
	let tag = $state('b');
	const steps = [
		() => { b = 0; f = false; os = [{ id: 4, t: 'b' }, { id: 2, t: 'b' }]; o = { id: 3, t: 'a' }; tag = 'div'; },
		() => { a = 4; b = 3; f = true; os = [{ id: 9, t: 'n' }, { id: 4, t: 'x y' }]; o = { id: 8, t: 'x y' }; tag = 'span'; },
		() => { a = 1; b = 5; f = false; os = [{ id: 4, t: 'cd' }, { id: 9, t: 'cd' }]; },
		() => { b = 2; s = 'b'; f = true; xs = [5]; os = [{ id: 4, t: 'a' }, { id: 9, t: 'b' }]; },
	];
	let step = 0;
</script>

<svelte:head><title>T {a}</title><title>U {s}</title><meta data-gen="x" name="g" content={'z'} />{#if f}<meta data-gen="x" name="h" content="on" />{/if}</svelte:head>
<output><div><div><span>{xs.length}</span></div></div></output>
<button onclick={() => steps[step++]()}>next</button>
