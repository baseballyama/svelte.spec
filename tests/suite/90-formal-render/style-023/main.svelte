<script>
	let a = $state(2);
	let b = $state(8);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([5, 3, 2]);
	let os = $state([{ id: 4, t: 'x y' }, { id: 2, t: 'cd' }, { id: 6, t: 'b' }, { id: 3, t: 'x y' }]);
	let o = $state({ id: 8, t: 'x y' });
	let tag = $state('span');
	const steps = [
		() => { b = 6; xs = [5, 6]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'x y' }]; o = { id: 4, t: 'q' }; },
		() => { b = 3; xs = [5, 6, 7, 8]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'b' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div style="color: blue; display: block" style:color|important={f ? 'red' : null}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
