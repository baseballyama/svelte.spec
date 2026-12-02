<script>
	import Child from './Child.svelte';
	let a = $state(3);
	let b = $state(5);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([6]);
	let os = $state([{ id: 6, t: 'cd' }, { id: 3, t: 'a' }, { id: 2, t: 'x y' }, { id: 4, t: 'x y' }, { id: 5, t: 'q' }]);
	let o = $state({ id: 3, t: 'b' });
	let tag = $state('svg');
	const steps = [
		() => { a = 6; b = 7; os = [{ id: 6, t: 'cd' }]; o = null; },
		() => { a = 2; b = 3; s = 'cd'; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div><Child x={a} y={f ? undefined : s + '!'} /></div></output>
<button onclick={() => steps[step++]()}>next</button>
