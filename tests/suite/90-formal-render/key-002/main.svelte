<script>
	let a = $state(5);
	let b = $state(2);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([2, 3, 6, 4, 5]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 4, t: 'q' }, { id: 5, t: 'cd' }, { id: 2, t: 'a' }, { id: 6, t: 'q' }]);
	let o = $state({ id: 7, t: 'cd' });
	let tag = $state(null);
	const steps = [
		() => { s = 'cd'; xs = [2, 6]; os = [{ id: 1, t: 'q' }]; o = null; tag = 'div'; },
		() => { a = 0; b = 7; s = 'x y'; f = true; xs = [6, 7, 2]; os = [{ id: 3, t: 'cd' }, { id: 5, t: 'a' }, { id: 1, t: 'q' }]; },
		() => { b = 0; s = 'q'; xs = [6, 2, 7]; os = [{ id: 3, t: 'cd' }, { id: 1, t: 'q' }, { id: 5, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output><div>{#key a % 2}w{b + 2}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
