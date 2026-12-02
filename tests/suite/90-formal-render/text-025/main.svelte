<script>
	let a = $state(5);
	let b = $state(2);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([5, 4, 1]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 4, t: 'cd' }, { id: 1, t: 'q' }, { id: 2, t: 'b' }]);
	let o = $state({ id: 6, t: 'b' });
	let tag = $state('div');
	const steps = [
		() => { a = 4; b = 9; s = 'cd'; xs = [5, 7]; tag = null; },
		() => { b = 1; xs = [5, 7, 8]; os = [{ id: 1, t: 'q' }, { id: 2, t: 'a' }, { id: 6, t: 'x y' }, { id: 4, t: 'b' }, { id: 9, t: 'n' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><span>v {a > 4}</span><div>{a > 2} / {!f}</div><div>{b} / {s + '!'}</div></output>
<button onclick={() => steps[step++]()}>next</button>
