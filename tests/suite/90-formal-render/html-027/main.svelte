<script>
	let a = $state(6);
	let b = $state(8);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([4, 6, 5]);
	let os = $state([{ id: 6, t: 'a' }]);
	let o = $state({ id: 4, t: 'b' });
	let tag = $state('div');
	const steps = [
		() => { b = 1; xs = [4, 6, 3, 2]; o = { id: 1, t: 'cd' }; tag = 'span'; },
		() => { os = [{ id: 9, t: 'n' }, { id: 6, t: 'b' }]; },
		() => { a = 8; os = [{ id: 6, t: 'q' }, { id: 4, t: 'a' }, { id: 1, t: 'a' }, { id: 2, t: 'a' }, { id: 3, t: 'q' }]; o = { id: 4, t: 'a' }; tag = 'b'; },
		() => { b = 8; s = 'a'; xs = [2, 4, 3, 7, 6]; os = [{ id: 6, t: 'q' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div>{@html s + ' &amp; ' + a}</div></output>
<button onclick={() => steps[step++]()}>next</button>
