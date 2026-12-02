<script>
	let a = $state(3);
	let b = $state(3);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([3, 6, 4, 1, 2]);
	let os = $state([{ id: 1, t: 'a' }, { id: 4, t: 'x y' }]);
	let o = $state({ id: 8, t: 'a' });
	let tag = $state('div');
	const steps = [
		() => { b = 7; s = 'cd'; xs = [6, 3, 4]; os = [{ id: 1, t: 'a' }]; o = { id: 1, t: 'a' }; tag = 'svg'; },
		() => { a = 5; s = 'x y'; f = false; xs = [2, 4, 5]; os = []; tag = 'span'; },
		() => { b = 4; s = 'q'; xs = [7, 2]; o = null; },
	];
	let step = 0;
</script>

<output><span>{!f} / {s}</span><span>v {a % 3 > 4 ? 'big' : 'small'} / {b > 4 ? 'big' : 'small'}</span><span>n: {a % 3} / {s + '!'}</span></output>
<button onclick={() => steps[step++]()}>next</button>
