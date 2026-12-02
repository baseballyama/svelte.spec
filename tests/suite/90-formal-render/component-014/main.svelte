<script>
	import Child from './Child.svelte';
	let a = $state(2);
	let b = $state(8);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([6, 3, 1]);
	let os = $state([{ id: 3, t: 'x y' }]);
	let o = $state({ id: 5, t: 'x y' });
	let tag = $state('span');
	const steps = [
		() => { a = 8; s = 'x y'; xs = [6, 7]; o = { id: 1, t: 'a' }; },
		() => { b = 9; s = 'a'; xs = [8, 6, 7]; os = [{ id: 3, t: 'q' }]; o = { id: 8, t: 'q' }; },
		() => { a = 0; b = 2; f = false; xs = [6, 7, 8]; },
	];
	let step = 0;
</script>

<output><div><Child x={xs.length}>{#snippet row(n)}<i>{n}</i>{/snippet}</Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
