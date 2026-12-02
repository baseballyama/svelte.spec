<script>
	let a = $state(7);
	let b = $state(1);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([5, 2, 3, 4, 6]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 3, t: 'cd' }, { id: 4, t: 'x y' }]);
	let o = $state({ id: 4, t: 'cd' });
	let tag = $state('span');
	const steps = [
		() => { xs = [5, 2, 3, 4]; os = [{ id: 6, t: 'x y' }, { id: 9, t: 'n' }]; o = { id: 3, t: 'q' }; tag = 'div'; },
		() => { a = 5; b = 2; xs = [5, 2, 3]; o = { id: 3, t: 'cd' }; },
	];
	let step = 0;
</script>

<output><div><b>{s + '!'}</b>{#key b}<div data-s={b % 3 > 4 ? 'big' : 'small'}><b>{!f}</b></div>{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
