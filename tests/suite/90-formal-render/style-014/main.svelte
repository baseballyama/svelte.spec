<script>
	let a = $state(0);
	let b = $state(6);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([3]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 5, t: 'a' }, { id: 3, t: 'q' }, { id: 4, t: 'b' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 3; b = 0; os = [{ id: 6, t: 'cd' }, { id: 5, t: 'q' }, { id: 9, t: 'n' }]; tag = 'div'; },
		() => { a = 7; s = 'cd'; xs = [3, 7]; os = [{ id: 5, t: 'q' }, { id: 9, t: 'n' }, { id: 6, t: 'cd' }]; tag = 'span'; },
		() => { a = 0; xs = [3]; os = []; },
		() => { xs = [3, 7, 8]; o = { id: 4, t: 'a' }; },
	];
	let step = 0;
</script>

<output><div style={f ? 'display: none' : null} style:color={f ? 'red' : null} style:background-color={a > 4 ? 'green' : 'yellow'}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
