<script>
	import Child from './Child.svelte';
	let a = $state(3);
	let b = $state(3);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([6, 4, 5, 3, 2]);
	let os = $state([{ id: 1, t: 'cd' }]);
	let o = $state({ id: 5, t: 'b' });
	let tag = $state('div');
	const steps = [
		() => { a = 8; xs = [3, 4, 5, 2, 6]; os = [{ id: 1, t: 'cd' }, { id: 9, t: 'n' }]; },
		() => { b = 6; s = 'b'; xs = [6, 5, 3]; os = []; tag = 'span'; },
		() => { a = 5; b = 7; xs = [6, 8, 7, 5]; o = null; },
		() => { b = 9; o = { id: 1, t: 'x y' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div><Child x={xs.length} y={'k'}>{#snippet row(n)}<i>{n}</i>{/snippet}<b>{b}</b></Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
