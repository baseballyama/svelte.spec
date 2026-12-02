<script>
	import Child from './Child.svelte';
	let a = $state(1);
	let b = $state(0);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([2]);
	let os = $state([{ id: 4, t: 'a' }, { id: 2, t: 'b' }, { id: 6, t: 'x y' }, { id: 3, t: 'x y' }]);
	let o = $state({ id: 2, t: 'x y' });
	let tag = $state('div');
	const steps = [
		() => { b = 3; xs = [2, 3, 6, 5]; o = { id: 7, t: 'a' }; tag = 'span'; },
		() => { b = 8; s = 'q'; xs = [7, 3, 2]; os = [{ id: 3, t: 'b' }, { id: 2, t: 'b' }, { id: 6, t: 'cd' }, { id: 9, t: 'n' }, { id: 4, t: 'a' }]; o = { id: 9, t: 'b' }; tag = 'section'; },
		() => { a = 4; xs = [3, 7]; os = [{ id: 4, t: 'cd' }, { id: 2, t: 'b' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div><Child x={b} y={f ? undefined : s}>{#snippet row(n)}<i>{n}</i>{/snippet}<b>{xs.length}</b></Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
