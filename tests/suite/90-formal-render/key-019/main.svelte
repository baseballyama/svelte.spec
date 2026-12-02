<script>
	let a = $state(4);
	let b = $state(2);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([2, 1, 4, 3, 5]);
	let os = $state([{ id: 2, t: 'a' }, { id: 6, t: 'x y' }]);
	let o = $state({ id: 7, t: 'q' });
	let tag = $state(null);
	const steps = [
		() => { a = 7; xs = [8, 7, 2]; os = [{ id: 6, t: 'b' }, { id: 2, t: 'x y' }]; o = { id: 2, t: 'cd' }; tag = 'span'; },
		() => { f = true; xs = [8, 7]; o = { id: 9, t: 'a' }; },
		() => { a = 3; b = 9; xs = [8]; os = [{ id: 2, t: 'x y' }, { id: 9, t: 'n' }, { id: 6, t: 'b' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div>{#key a}<div data-v={a + 1}><b>{s}</b></div>{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
