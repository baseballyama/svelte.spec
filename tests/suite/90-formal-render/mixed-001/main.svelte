<script>
	let a = $state(3);
	let b = $state(3);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 1, t: 'x y' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 9; b = 2; f = false; xs = [3]; os = [{ id: 1, t: 'x y' }, { id: 9, t: 'n' }]; o = { id: 2, t: 'x y' }; },
		() => { a = 6; b = 5; xs = [3, 8, 7]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'x y' }]; o = { id: 9, t: 'q' }; tag = 'b'; },
		() => { a = 4; s = 'a'; xs = [2]; os = [{ id: 1, t: 'b' }, { id: 9, t: 'b' }]; o = { id: 6, t: 'b' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div><em>e</em>{s + '!'}{#key b}<section>{#each xs as x (x)}<span>{x}</span>{a + 3 > 6}{/each}</section>{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
