<script>
	let a = $state(4);
	let b = $state(5);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 2, t: 'q' }, { id: 5, t: 'x y' }, { id: 6, t: 'q' }, { id: 1, t: 'a' }, { id: 3, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 3; b = 0; xs = [3, 1, 2]; os = [{ id: 6, t: 'q' }, { id: 3, t: 'cd' }, { id: 2, t: 'q' }, { id: 5, t: 'x y' }, { id: 1, t: 'a' }]; o = { id: 7, t: 'x y' }; },
		() => { b = 3; xs = [3, 7, 8]; os = [{ id: 3, t: 'cd' }, { id: 6, t: 'cd' }, { id: 9, t: 'n' }]; o = null; },
		() => { a = 4; os = [{ id: 3, t: 'a' }, { id: 4, t: 'q' }, { id: 2, t: 'a' }]; },
		() => { a = 9; b = 7; f = false; xs = [7, 3]; os = [{ id: 4, t: 'q' }, { id: 3, t: 'cd' }, { id: 9, t: 'n' }]; o = { id: 9, t: 'a' }; },
	];
	let step = 0;
</script>

<output><div>v {b * 2}</div><div>{s}</div><span>{b + 2} / {!f}</span></output>
<button onclick={() => steps[step++]()}>next</button>
