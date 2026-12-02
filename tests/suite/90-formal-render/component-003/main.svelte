<script>
	import Child from './Child.svelte';
	let a = $state(4);
	let b = $state(3);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([5, 3]);
	let os = $state([{ id: 6, t: 'b' }, { id: 4, t: 'cd' }, { id: 5, t: 'a' }, { id: 3, t: 'b' }]);
	let o = $state({ id: 6, t: 'b' });
	let tag = $state(null);
	const steps = [
		() => { a = 5; f = false; xs = [8, 5, 7, 3]; os = [{ id: 6, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 6, t: 'q' }; },
		() => { a = 6; b = 4; f = true; xs = [7, 8]; os = [{ id: 6, t: 'q' }, { id: 9, t: 'b' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div><Child x={a + 3} /></div></output>
<button onclick={() => steps[step++]()}>next</button>
