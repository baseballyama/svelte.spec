<script>
	let a = $state(8);
	let b = $state(6);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([4, 1, 6, 5, 3]);
	let os = $state([{ id: 1, t: 'x y' }, { id: 6, t: 'q' }, { id: 4, t: 'x y' }, { id: 3, t: 'q' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 1; f = false; os = []; tag = 'svg'; },
		() => { a = 5; b = 7; s = 'x y'; f = true; os = [{ id: 5, t: 'x y' }, { id: 3, t: 'b' }, { id: 1, t: 'cd' }, { id: 6, t: 'cd' }]; o = { id: 1, t: 'cd' }; tag = 'section'; },
		() => { a = 1; xs = [1, 4]; os = []; },
		() => { s = 'b'; f = false; os = [{ id: 2, t: 'q' }, { id: 4, t: 'q' }, { id: 5, t: 'q' }]; o = { id: 3, t: 'x y' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>{#key b}<section>{#each xs as x (x)}<span>{x}</span><i>{a + 2}</i>{/each}</section>{/key}<section>{#each xs as x (x)}<span>{x}</span>{#key b}{s + '!'}{/key}{/each}</section></div></output>
<button onclick={() => steps[step++]()}>next</button>
