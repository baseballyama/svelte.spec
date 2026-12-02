<script>
	let a = $state(3);
	let b = $state(9);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([2, 3]);
	let os = $state([]);
	let o = $state({ id: 8, t: 'q' });
	let tag = $state('div');
	const steps = [
		() => { a = 9; s = 'cd'; xs = [3, 7, 2]; },
		() => { xs = [2, 3, 7]; os = [{ id: 5, t: 'q' }, { id: 1, t: 'cd' }, { id: 3, t: 'b' }, { id: 4, t: 'cd' }, { id: 6, t: 'q' }]; o = null; },
		() => { b = 5; s = 'a'; xs = [4, 3, 2, 1]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div style="color: blue; display: block" style:color|important={f ? 'red' : null}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
