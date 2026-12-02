<script>
	import Child from './Child.svelte';
	let a = $state(6);
	let b = $state(7);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([2, 4, 3]);
	let os = $state([{ id: 2, t: 'x y' }, { id: 3, t: 'cd' }, { id: 6, t: 'b' }, { id: 4, t: 'x y' }, { id: 1, t: 'cd' }]);
	let o = $state({ id: 1, t: 'x y' });
	let tag = $state('b');
	const steps = [
		() => { s = 'cd'; f = false; os = [{ id: 5, t: 'a' }, { id: 2, t: 'q' }, { id: 1, t: 'q' }, { id: 4, t: 'b' }, { id: 3, t: 'cd' }]; o = null; tag = 'section'; },
		() => { xs = [2]; os = [{ id: 5, t: 'q' }, { id: 2, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 4, t: 'b' }; tag = null; },
		() => { a = 7; s = 'b'; f = true; os = [{ id: 5, t: 'b' }, { id: 2, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 3, t: 'a' }; },
		() => { a = 3; b = 1; s = 'x y'; f = false; xs = [7, 8, 2]; os = [{ id: 5, t: 'b' }]; o = { id: 2, t: 'q' }; },
	];
	let step = 0;
</script>

<output><div><Child x={xs.length} y={f ? undefined : b % 3 > 4 ? 'big' : 'small'} /></div></output>
<button onclick={() => steps[step++]()}>next</button>
