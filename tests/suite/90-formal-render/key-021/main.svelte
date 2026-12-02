<script>
	let a = $state(2);
	let b = $state(5);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([5, 1]);
	let os = $state([{ id: 1, t: 'q' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { b = 6; xs = [5]; os = [{ id: 1, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 2, t: 'x y' }; tag = 'div'; },
		() => { s = 'q'; xs = [7, 8, 5]; os = [{ id: 1, t: 'q' }, { id: 9, t: 'a' }]; o = { id: 3, t: 'a' }; tag = 'svg'; },
		() => { b = 4; s = 'a'; f = true; xs = [5, 8, 7]; o = null; },
		() => { a = 1; b = 7; os = [{ id: 1, t: 'q' }, { id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<output><div>{#key a % 2}<em>e</em>{s}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
