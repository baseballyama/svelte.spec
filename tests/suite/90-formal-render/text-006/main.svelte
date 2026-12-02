<script>
	let a = $state(3);
	let b = $state(6);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([1, 6, 2]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 2, t: 'x y' }, { id: 4, t: 'cd' }, { id: 6, t: 'a' }, { id: 1, t: 'cd' }]);
	let o = $state({ id: 8, t: 'x y' });
	let tag = $state('svg');
	const steps = [
		() => { a = 9; s = 'b'; xs = [6, 7, 1]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'cd' }]; o = { id: 2, t: 'b' }; tag = 'div'; },
		() => { s = 'a'; xs = [7, 8, 6]; os = [{ id: 5, t: 'x y' }, { id: 9, t: 'n' }]; o = { id: 3, t: 'q' }; },
		() => { a = 5; b = 7; s = 'q'; xs = [8, 7]; os = [{ id: 5, t: 'a' }, { id: 9, t: 'n' }]; o = null; tag = null; },
		() => { os = [{ id: 5, t: 'a' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><span>v {s + '!'} / {s + '!'}</span><span>{!f}</span></output>
<button onclick={() => steps[step++]()}>next</button>
