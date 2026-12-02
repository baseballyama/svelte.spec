<script>
	let a = $state(1);
	let b = $state(2);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([6]);
	let os = $state([{ id: 4, t: 'q' }, { id: 2, t: 'b' }, { id: 1, t: 'b' }, { id: 5, t: 'cd' }, { id: 3, t: 'cd' }]);
	let o = $state({ id: 8, t: 'b' });
	let tag = $state('span');
	const steps = [
		() => { s = 'a'; os = [{ id: 2, t: 'b' }, { id: 9, t: 'n' }, { id: 4, t: 'q' }]; tag = 'b'; },
		() => { a = 9; b = 9; os = [{ id: 9, t: 'q' }, { id: 2, t: 'b' }, { id: 4, t: 'a' }]; o = { id: 6, t: 'a' }; },
		() => { a = 0; s = 'q'; f = false; os = [{ id: 9, t: 'cd' }]; o = null; tag = null; },
	];
	let step = 0;
</script>

<output><div>v {b % 3 % 2 === 0} / {a * 2 > 6}</div><div>{'m n'}</div><span>{b > 3}</span></output>
<button onclick={() => steps[step++]()}>next</button>
