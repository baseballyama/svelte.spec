<script>
	let a = $state(1);
	let b = $state(2);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([6]);
	let os = $state([{ id: 1, t: 'q' }, { id: 4, t: 'b' }, { id: 5, t: 'b' }, { id: 3, t: 'b' }, { id: 2, t: 'b' }]);
	let o = $state({ id: 5, t: 'cd' });
	let tag = $state('b');
	const steps = [
		() => { s = 'b'; xs = [7, 8, 6]; os = []; o = null; },
		() => { s = 'a'; f = true; xs = [3, 1, 4, 6, 5]; os = [{ id: 1, t: 'x y' }]; },
		() => { s = 'cd'; xs = [7, 3, 8]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'q' }]; o = { id: 7, t: 'q' }; },
	];
	let step = 0;
</script>

<output><div>{#if !f}<div data-v={a * 2}>{f}</div>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
