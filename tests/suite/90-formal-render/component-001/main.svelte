<script>
	import Child from './Child.svelte';
	let a = $state(6);
	let b = $state(2);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([1, 5, 4, 2, 6]);
	let os = $state([{ id: 4, t: 'cd' }, { id: 6, t: 'b' }, { id: 3, t: 'x y' }, { id: 5, t: 'q' }, { id: 1, t: 'cd' }]);
	let o = $state({ id: 5, t: 'a' });
	let tag = $state('div');
	const steps = [
		() => { f = true; xs = [2, 6]; os = [{ id: 4, t: 'cd' }]; tag = 'span'; },
		() => { s = 'cd'; f = false; xs = [2, 8, 7]; os = [{ id: 4, t: 'cd' }, { id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<output><div><Child x={a % 3}>{#snippet row(n)}<i>{n}</i>{/snippet}</Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
