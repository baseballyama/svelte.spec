<script>
	import Child from './Child.svelte';
	let a = $state(4);
	let b = $state(7);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([3, 4, 6, 1, 5]);
	let os = $state([]);
	let o = $state({ id: 9, t: 'q' });
	let tag = $state('div');
	const steps = [
		() => { b = 4; os = [{ id: 2, t: 'x y' }]; o = { id: 1, t: 'cd' }; },
		() => { f = false; xs = []; os = [{ id: 9, t: 'n' }, { id: 2, t: 'q' }]; o = null; },
		() => { a = 2; b = 2; s = 'b'; xs = [4, 5]; os = [{ id: 2, t: 'x y' }, { id: 4, t: 'b' }]; o = { id: 6, t: 'cd' }; },
	];
	let step = 0;
</script>

<output><div><Child x={xs.length} y={f ? undefined : 'z'}><b>{b}</b></Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
