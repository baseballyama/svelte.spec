<script>
	let a = $state(2);
	let b = $state(1);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([1, 3]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { a = 9; s = 'a'; f = false; os = [{ id: 3, t: 'b' }]; tag = 'span'; },
		() => { b = 2; s = 'b'; xs = [4, 2, 6]; tag = 'div'; },
		() => { a = 6; b = 5; f = true; xs = [6, 2, 8, 4, 7]; os = []; },
		() => { b = 8; s = 'cd'; xs = [2, 6, 8]; os = [{ id: 6, t: 'q' }, { id: 4, t: 'a' }, { id: 2, t: 'b' }, { id: 5, t: 'q' }]; o = { id: 5, t: 'b' }; },
	];
	let step = 0;
</script>

<output><div style={f ? 'display: none' : null} style:color|important={f ? 'red' : null}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
