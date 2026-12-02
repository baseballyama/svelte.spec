<script>
	let a = $state(5);
	let b = $state(9);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([6, 5, 1, 4, 3]);
	let os = $state([]);
	let o = $state({ id: 6, t: 'cd' });
	let tag = $state('svg');
	const steps = [
		() => { f = true; xs = [3, 7, 4, 5, 6, 1]; tag = null; },
		() => { b = 0; xs = [7, 8, 3, 4]; os = [{ id: 1, t: 'x y' }, { id: 2, t: 'q' }]; o = { id: 8, t: 'a' }; },
		() => { a = 3; f = false; xs = [7, 8]; os = [{ id: 1, t: 'x y' }]; o = { id: 5, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div>{#if xs.length % 2 === 0}{s + '!'}{:else}<span>{a + 3}</span>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
