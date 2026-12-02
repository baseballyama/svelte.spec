<script>
	let a = $state(3);
	let b = $state(9);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([3, 5, 6]);
	let os = $state([{ id: 5, t: 'x y' }, { id: 6, t: 'cd' }, { id: 4, t: 'q' }]);
	let o = $state({ id: 6, t: 'a' });
	let tag = $state(null);
	const steps = [
		() => { s = 'x y'; xs = [5, 6, 3, 2, 4]; os = [{ id: 5, t: 'q' }, { id: 6, t: 'x y' }]; o = null; },
		() => { a = 5; f = false; xs = [5]; os = [{ id: 5, t: 'a' }, { id: 6, t: 'x y' }, { id: 4, t: 'a' }, { id: 2, t: 'cd' }, { id: 1, t: 'a' }]; o = { id: 9, t: 'b' }; },
		() => { b = 4; xs = [7, 5]; os = [{ id: 6, t: 'cd' }, { id: 3, t: 'b' }, { id: 4, t: 'x y' }]; tag = 'svg'; },
		() => { a = 9; s = 'b'; xs = [7]; o = { id: 1, t: 'x y' }; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div data-q="{s}" id="k" data-n={b % 3}>y z{'k'}</div></output>
<button onclick={() => steps[step++]()}>next</button>
