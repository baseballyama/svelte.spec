<script>
	let a = $state(4);
	let b = $state(9);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([3, 2]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 1, t: 'b' }, { id: 2, t: 'cd' }, { id: 5, t: 'q' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { a = 6; b = 0; xs = [3, 7, 8]; os = [{ id: 5, t: 'cd' }, { id: 2, t: 'cd' }, { id: 6, t: 'x y' }, { id: 1, t: 'b' }, { id: 9, t: 'n' }]; o = { id: 6, t: 'a' }; tag = 'b'; },
		() => { a = 7; b = 2; xs = [7, 8, 3]; os = [{ id: 6, t: 'a' }, { id: 9, t: 'n' }, { id: 5, t: 'cd' }, { id: 2, t: 'cd' }, { id: 1, t: 'b' }]; o = { id: 2, t: 'cd' }; },
		() => { a = 5; xs = [7]; os = []; o = { id: 5, t: 'x y' }; tag = 'span'; },
		() => { s = 'x y'; xs = [7, 8]; o = null; tag = null; },
	];
	let step = 0;
</script>

<output><div><section>{#each xs as x}<span>{x}</span><em>e</em>{b * 2}{/each}</section><div data-s={'m n'}>{#if !f}y z{b % 3}{/if}</div></div></output>
<button onclick={() => steps[step++]()}>next</button>
