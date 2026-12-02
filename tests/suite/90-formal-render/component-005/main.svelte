<script>
	import Child from './Child.svelte';
	let a = $state(5);
	let b = $state(1);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([6, 1]);
	let os = $state([{ id: 2, t: 'x y' }, { id: 5, t: 'x y' }, { id: 4, t: 'cd' }, { id: 1, t: 'x y' }, { id: 6, t: 'b' }]);
	let o = $state({ id: 7, t: 'q' });
	let tag = $state('div');
	const steps = [
		() => { b = 7; xs = [6]; o = null; },
		() => { b = 0; xs = [8, 7, 6]; os = [{ id: 4, t: 'b' }, { id: 1, t: 'b' }, { id: 3, t: 'b' }]; o = { id: 6, t: 'a' }; },
		() => { s = 'x y'; xs = [6, 8, 7]; os = [{ id: 4, t: 'q' }]; o = { id: 3, t: 'q' }; tag = 'section'; },
		() => { a = 6; s = 'q'; xs = [6, 7]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'q' }]; },
	];
	let step = 0;
</script>

<output><div><Child x={b * 2} y={f ? undefined : s}>{#snippet row(n)}<i>{n}</i>{/snippet}<b>{a % 3}</b></Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
