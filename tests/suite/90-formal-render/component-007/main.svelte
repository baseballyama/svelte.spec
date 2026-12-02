<script>
	import Child from './Child.svelte';
	let a = $state(2);
	let b = $state(8);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([6]);
	let os = $state([{ id: 6, t: 'q' }, { id: 4, t: 'a' }]);
	let o = $state({ id: 6, t: 'cd' });
	let tag = $state('div');
	const steps = [
		() => { b = 0; s = 'q'; o = null; },
		() => { b = 6; os = [{ id: 4, t: 'cd' }, { id: 6, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 3, t: 'x y' }; tag = 'svg'; },
		() => { a = 9; b = 0; f = false; xs = [8, 6, 7]; os = [{ id: 4, t: 'q' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div><Child x={xs.length} y={s + '!'}>{#snippet row(n)}<i>{n}</i>{/snippet}<b>{s}</b></Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
