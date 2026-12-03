<script>
	let a = $state(8);
	let b = $state(6);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([5, 1, 2]);
	let os = $state([{ id: 2, t: 'a' }, { id: 4, t: 'q' }, { id: 3, t: 'q' }, { id: 6, t: 'x y' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { a = 6; b = 3; xs = [1, 5]; os = [{ id: 1, t: 'a' }]; tag = 'section'; },
		() => { f = false; xs = [4]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'cd' }]; o = { id: 9, t: 'q' }; },
		() => { a = 2; b = 9; f = true; xs = [1, 5, 4, 6, 3]; os = [{ id: 9, t: 'b' }]; o = { id: 4, t: 'cd' }; },
	];
	let step = 0;
</script>

<svelte:head><meta data-gen="x" name="g" content={'z'} />{#if f}<meta data-gen="x" name="h" content="on" />{/if}</svelte:head>
<output><b>{a * 2}</b></output>
<button onclick={() => steps[step++]()}>next</button>
