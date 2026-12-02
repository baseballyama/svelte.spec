<script>
	let a = $state(7);
	let b = $state(8);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([2]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 2; b = 7; xs = [2, 7]; },
		() => { o = { id: 4, t: 'a' }; tag = 'div'; },
		() => { a = 8; s = 'a'; xs = [7, 2]; os = [{ id: 5, t: 'b' }, { id: 2, t: 'b' }, { id: 4, t: 'cd' }, { id: 1, t: 'q' }, { id: 3, t: 'a' }]; o = { id: 7, t: 'x y' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div><i>{b > 4 ? 'big' : 'small'}</i>{#key b}y z{a + 2 > 6}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
