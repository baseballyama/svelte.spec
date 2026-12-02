<script>
	let a = $state(7);
	let b = $state(0);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([6]);
	let os = $state([]);
	let o = $state({ id: 4, t: 'a' });
	let tag = $state(null);
	const steps = [
		() => { a = 1; xs = []; os = [{ id: 2, t: 'x y' }, { id: 4, t: 'a' }, { id: 1, t: 'b' }]; o = null; tag = 'div'; },
		() => { b = 2; os = [{ id: 3, t: 'a' }, { id: 5, t: 'x y' }, { id: 4, t: 'cd' }, { id: 6, t: 'q' }]; o = { id: 5, t: 'b' }; },
		() => { a = 4; b = 1; s = 'x y'; xs = [4, 3, 5, 6, 1]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'a' }]; o = { id: 1, t: 'q' }; },
		() => { b = 5; xs = [4, 7]; os = [{ id: 3, t: 'cd' }, { id: 9, t: 'cd' }]; o = null; },
	];
	let step = 0;
</script>

<output><div hidden aria-label="n{b + 3}-{'z'}" data-n={b * 2} data-q="{s + '!'}">{b + 1}</div></output>
<button onclick={() => steps[step++]()}>next</button>
