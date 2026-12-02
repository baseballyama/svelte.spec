<script>
	import Child from './Child.svelte';
	let a = $state(8);
	let b = $state(1);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 5, t: 'b' }]);
	let o = $state({ id: 7, t: 'q' });
	let tag = $state(null);
	const steps = [
		() => { a = 5; b = 0; xs = [6]; os = [{ id: 5, t: 'a' }, { id: 9, t: 'n' }]; o = null; },
		() => { a = 7; s = 'a'; xs = [7, 6]; os = [{ id: 1, t: 'a' }]; },
	];
	let step = 0;
</script>

<output><div><Child x={xs.length}>{#snippet row(n)}<i>{n}</i>{/snippet}</Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
