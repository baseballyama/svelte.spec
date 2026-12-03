<script>
	let a = $state(3);
	let b = $state(2);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([6]);
	let os = $state([{ id: 4, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { a = 1; b = 6; o = { id: 4, t: 'q' }; },
		() => { a = 9; f = true; xs = [7, 6]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'cd' }]; tag = 'svg'; },
		() => { a = 0; b = 7; os = [{ id: 9, t: 'cd' }]; o = null; tag = 'span'; },
		() => { b = 2; f = false; xs = [7, 8]; o = { id: 6, t: 'q' }; tag = 'b'; },
	];
	let step = 0;
</script>

<svelte:head><title>T {s + '!'}</title><meta data-gen="x" name="g" content={xs.length > 4 ? 'big' : 'small'} />{#if f}<meta data-gen="x" name="h" content="on" />{/if}</svelte:head>
<output><em>e</em>{'m n'}</output>
<button onclick={() => steps[step++]()}>next</button>
