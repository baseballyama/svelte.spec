<script>
	import Child from './Child.svelte';
	let a = $state(4);
	let b = $state(1);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([2, 4, 1]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 4, t: 'q' }, { id: 2, t: 'x y' }, { id: 5, t: 'q' }, { id: 6, t: 'x y' }]);
	let o = $state({ id: 1, t: 'a' });
	let tag = $state('svg');
	const steps = [
		() => { a = 2; s = 'cd'; xs = [2, 7, 8]; os = [{ id: 4, t: 'b' }, { id: 2, t: 'b' }, { id: 1, t: 'x y' }, { id: 9, t: 'n' }]; tag = 'div'; },
		() => { b = 6; s = 'a'; xs = [6, 5, 4, 2]; o = null; },
		() => { a = 4; s = 'cd'; xs = [3, 2, 1]; os = [{ id: 5, t: 'cd' }, { id: 6, t: 'q' }]; o = { id: 1, t: 'x y' }; tag = null; },
		() => { b = 0; s = 'x y'; f = false; xs = [3, 8, 7, 2, 1]; os = [{ id: 4, t: 'q' }, { id: 3, t: 'cd' }, { id: 6, t: 'q' }, { id: 5, t: 'x y' }]; o = { id: 4, t: 'a' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div><Child x={xs.length} /></div></output>
<button onclick={() => steps[step++]()}>next</button>
