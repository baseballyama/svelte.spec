<script>
	import Child from './Child.svelte';
	let a = $state(6);
	let b = $state(3);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([5, 3, 6, 2]);
	let os = $state([{ id: 2, t: 'a' }]);
	let o = $state({ id: 2, t: 'a' });
	let tag = $state('section');
	const steps = [
		() => { s = 'x y'; xs = [7, 8, 5, 3]; o = null; },
		() => { a = 4; b = 0; s = 'q'; xs = [8, 7]; tag = 'span'; },
		() => { a = 0; o = { id: 3, t: 'a' }; tag = null; },
	];
	let step = 0;
</script>

<output><div><Child x={a * 2} /></div></output>
<button onclick={() => steps[step++]()}>next</button>
