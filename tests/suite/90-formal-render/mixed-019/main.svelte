<script>
	let a = $state(8);
	let b = $state(1);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([1, 6, 5, 4, 2]);
	let os = $state([{ id: 3, t: 'q' }, { id: 2, t: 'cd' }, { id: 1, t: 'q' }, { id: 6, t: 'x y' }]);
	let o = $state({ id: 9, t: 'q' });
	let tag = $state('b');
	const steps = [
		() => { a = 7; s = 'q'; f = false; xs = [5, 6, 4, 1]; os = [{ id: 1, t: 'q' }, { id: 6, t: 'a' }, { id: 2, t: 'cd' }, { id: 3, t: 'q' }, { id: 9, t: 'n' }]; o = null; tag = 'div'; },
		() => { b = 2; s = 'x y'; xs = [6, 5, 7, 4]; os = [{ id: 6, t: 'a' }, { id: 1, t: 'cd' }, { id: 3, t: 'q' }, { id: 2, t: 'b' }, { id: 9, t: 'n' }]; tag = 'span'; },
		() => { a = 6; b = 3; s = 'a'; xs = [6, 7]; os = [{ id: 1, t: 'cd' }, { id: 4, t: 'x y' }, { id: 5, t: 'q' }]; },
	];
	let step = 0;
</script>

<output><div><section>{#each xs as x}<span>{x}</span><section>{#each xs as x}<span>{x}</span><span>{b * 2}</span>{/each}</section>{/each}</section>x{'k'}</div></output>
<button onclick={() => steps[step++]()}>next</button>
