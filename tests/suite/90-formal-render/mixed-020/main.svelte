<script>
	let a = $state(6);
	let b = $state(4);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([6, 4, 5, 2]);
	let os = $state([{ id: 5, t: 'x y' }, { id: 3, t: 'x y' }, { id: 4, t: 'b' }, { id: 1, t: 'b' }]);
	let o = $state({ id: 8, t: 'cd' });
	let tag = $state('div');
	const steps = [
		() => { a = 8; s = 'q'; os = [{ id: 3, t: 'x y' }, { id: 5, t: 'x y' }]; },
		() => { s = 'a'; f = true; xs = [6]; os = [{ id: 5, t: 'a' }, { id: 3, t: 'cd' }, { id: 6, t: 'q' }]; o = null; },
		() => { s = 'q'; xs = [1, 5, 2]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'cd' }]; },
	];
	let step = 0;
</script>

<output><div>y z{s}{#key b}{#key b}{!f}{/key}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
