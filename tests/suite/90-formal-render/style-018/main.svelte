<script>
	let a = $state(6);
	let b = $state(3);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([5, 3, 2, 1, 4]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 3, t: 'a' }, { id: 1, t: 'q' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { b = 5; s = 'a'; xs = [5, 3]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'a' }, { id: 6, t: 'cd' }]; },
		() => { a = 2; s = 'cd'; xs = [7, 5]; os = [{ id: 9, t: 'cd' }, { id: 3, t: 'a' }]; },
		() => { f = false; xs = [3, 6, 2, 1, 4]; os = [{ id: 3, t: 'x y' }, { id: 9, t: 'cd' }]; tag = 'div'; },
		() => { xs = [7, 3]; o = { id: 1, t: 'a' }; },
	];
	let step = 0;
</script>

<output><div style="color: blue; display: block" style:color|important={f ? 'red' : null} style:background-color={a > 4 ? 'green' : 'yellow'}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
