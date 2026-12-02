<script>
	import Child from './Child.svelte';
	let a = $state(3);
	let b = $state(7);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([5, 1]);
	let os = $state([{ id: 2, t: 'x y' }, { id: 6, t: 'q' }, { id: 1, t: 'q' }, { id: 5, t: 'cd' }, { id: 4, t: 'a' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { f = true; xs = [6]; os = [{ id: 1, t: 'a' }, { id: 5, t: 'b' }, { id: 4, t: 'cd' }]; tag = 'b'; },
		() => { a = 7; xs = [6, 7]; o = { id: 8, t: 'b' }; tag = 'div'; },
		() => { b = 0; f = false; os = [{ id: 3, t: 'q' }, { id: 6, t: 'x y' }, { id: 5, t: 'b' }, { id: 4, t: 'q' }, { id: 1, t: 'cd' }]; o = null; },
	];
	let step = 0;
</script>

<output><div><Child x={b % 3}>{#snippet row(n)}<i>{n}</i>{/snippet}</Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
