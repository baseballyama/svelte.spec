<script>
	let a = $state(4);
	let b = $state(0);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([4, 6, 3]);
	let os = $state([{ id: 5, t: 'q' }, { id: 1, t: 'cd' }]);
	let o = $state({ id: 7, t: 'x y' });
	let tag = $state('b');
	const steps = [
		() => { b = 6; xs = [7, 4, 8]; os = [{ id: 5, t: 'x y' }, { id: 9, t: 'n' }]; o = null; },
		() => { b = 3; os = [{ id: 5, t: 'x y' }]; },
		() => { b = 9; f = false; xs = [4, 7]; os = [{ id: 5, t: 'x y' }, { id: 9, t: 'n' }]; o = { id: 3, t: 'b' }; },
		() => { b = 1; xs = [4]; os = [{ id: 9, t: 'x y' }, { id: 5, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output><div hidden data-q="{s + '!'}" aria-label="n{xs.length}-{s + '!'}"><span>{xs.length}</span></div></output>
<button onclick={() => steps[step++]()}>next</button>
