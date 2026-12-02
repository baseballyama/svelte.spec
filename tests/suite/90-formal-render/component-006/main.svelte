<script>
	import Child from './Child.svelte';
	let a = $state(0);
	let b = $state(4);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([3, 1, 5, 6, 4]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { s = 'x y'; f = false; os = [{ id: 1, t: 'cd' }, { id: 3, t: 'b' }]; o = { id: 8, t: 'b' }; },
		() => { a = 5; s = 'a'; xs = [7, 1, 8, 3, 5]; os = [{ id: 3, t: 'b' }, { id: 1, t: 'x y' }]; o = { id: 6, t: 'a' }; },
		() => { b = 7; f = true; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div><Child x={a % 3} /></div></output>
<button onclick={() => steps[step++]()}>next</button>
