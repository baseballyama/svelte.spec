<script>
	import Child from './Child.svelte';
	let a = $state(2);
	let b = $state(5);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([4, 6, 3, 5]);
	let os = $state([{ id: 4, t: 'cd' }, { id: 5, t: 'q' }, { id: 2, t: 'cd' }]);
	let o = $state({ id: 5, t: 'x y' });
	let tag = $state(null);
	const steps = [
		() => { a = 7; b = 3; xs = [7, 4]; os = [{ id: 4, t: 'cd' }]; tag = 'b'; },
		() => { s = 'b'; },
	];
	let step = 0;
</script>

<output><div><Child x={b * 2} y={'m n'}>{#snippet row(n)}<i>{n}</i>{/snippet}<b>{a}</b></Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
