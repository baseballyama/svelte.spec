<script>
	let a = $state(5);
	let b = $state(3);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([5, 2, 1]);
	let os = $state([{ id: 1, t: 'a' }, { id: 4, t: 'a' }, { id: 5, t: 'x y' }, { id: 2, t: 'q' }]);
	let o = $state({ id: 6, t: 'cd' });
	let tag = $state('svg');
	const steps = [
		() => { a = 9; s = 'q'; xs = []; os = [{ id: 4, t: 'a' }, { id: 5, t: 'x y' }, { id: 1, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 5, t: 'b' }; tag = 'section'; },
		() => { s = 'cd'; o = { id: 2, t: 'x y' }; tag = 'b'; },
		() => { b = 9; s = 'x y'; xs = [4, 3, 1]; os = [{ id: 4, t: 'a' }]; },
		() => { xs = [5, 6, 4, 2]; o = { id: 3, t: 'a' }; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div>{f}<div data-s={'z'}><div data-s={s + '!'}>y z{b + 3 > 4 ? 'big' : 'small'}</div></div></div></output>
<button onclick={() => steps[step++]()}>next</button>
