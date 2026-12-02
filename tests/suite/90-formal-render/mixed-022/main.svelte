<script>
	let a = $state(2);
	let b = $state(6);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([4, 5, 3, 6, 2]);
	let os = $state([{ id: 3, t: 'a' }, { id: 1, t: 'cd' }, { id: 2, t: 'a' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 7; b = 8; s = 'cd'; xs = [1, 6, 5]; os = [{ id: 3, t: 'a' }, { id: 2, t: 'a' }, { id: 1, t: 'cd' }, { id: 9, t: 'n' }]; },
		() => { a = 3; s = 'b'; xs = [6, 5, 1]; os = [{ id: 3, t: 'b' }, { id: 6, t: 'b' }]; o = { id: 8, t: 'a' }; tag = 'div'; },
		() => { b = 3; s = 'x y'; f = false; xs = [5, 6, 7]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'b' }]; tag = 'span'; },
		() => { a = 7; f = true; xs = [8, 7, 5, 6]; os = [{ id: 9, t: 'n' }]; o = null; },
	];
	let step = 0;
</script>

<output><div>{#key b}{#key b}{s}{/key}{/key}<section>{#each xs as x}<span>{x}</span><div data-s={b % 3 > 4 ? 'big' : 'small'}>w{!f}</div>{/each}</section></div></output>
<button onclick={() => steps[step++]()}>next</button>
