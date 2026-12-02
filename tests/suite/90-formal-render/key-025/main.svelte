<script>
	let a = $state(2);
	let b = $state(2);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([1, 2, 6]);
	let os = $state([{ id: 3, t: 'q' }, { id: 1, t: 'a' }]);
	let o = $state({ id: 7, t: 'cd' });
	let tag = $state('div');
	const steps = [
		() => { a = 0; s = 'cd'; xs = [1]; os = [{ id: 3, t: 'q' }]; o = { id: 1, t: 'x y' }; tag = 'section'; },
		() => { a = 5; s = 'x y'; f = false; xs = [7, 1]; os = [{ id: 4, t: 'x y' }, { id: 2, t: 'x y' }, { id: 6, t: 'a' }, { id: 1, t: 'a' }, { id: 5, t: 'a' }]; tag = null; },
	];
	let step = 0;
</script>

<output><div>{#key f}<em>e</em>{'k'}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
