<script>
	let a = $state(2);
	let b = $state(5);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([1, 2, 5, 6, 4]);
	let os = $state([{ id: 5, t: 'b' }, { id: 6, t: 'a' }, { id: 2, t: 'b' }, { id: 3, t: 'b' }]);
	let o = $state({ id: 1, t: 'cd' });
	let tag = $state('section');
	const steps = [
		() => { b = 7; s = 'q'; xs = []; os = [{ id: 2, t: 'q' }, { id: 3, t: 'a' }]; o = null; tag = null; },
		() => { a = 9; b = 5; s = 'a'; f = false; os = [{ id: 4, t: 'a' }, { id: 1, t: 'b' }]; },
		() => { b = 7; xs = [4, 5, 1]; os = [{ id: 4, t: 'a' }, { id: 9, t: 'n' }, { id: 1, t: 'b' }]; o = { id: 2, t: 'cd' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div style="color: blue; display: block" style:color|important={f ? 'red' : null}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
