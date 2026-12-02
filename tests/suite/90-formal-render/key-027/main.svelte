<script>
	let a = $state(0);
	let b = $state(4);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([1, 3]);
	let os = $state([{ id: 2, t: 'b' }, { id: 5, t: 'a' }]);
	let o = $state({ id: 9, t: 'a' });
	let tag = $state('svg');
	const steps = [
		() => { a = 6; b = 2; f = false; xs = [7, 8, 1]; os = [{ id: 2, t: 'x y' }, { id: 9, t: 'n' }]; },
		() => { a = 2; b = 3; f = true; xs = [8, 7]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'b' }]; o = null; },
		() => { b = 8; s = 'x y'; f = false; xs = [5, 2, 3]; os = [{ id: 9, t: 'b' }]; o = { id: 4, t: 'b' }; tag = 'b'; },
		() => { a = 4; b = 7; s = 'cd'; f = true; xs = [7, 5, 2, 8]; os = [{ id: 9, t: 'a' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div>{#key f}<div><i>{a % 3 > 4}</i></div>{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
