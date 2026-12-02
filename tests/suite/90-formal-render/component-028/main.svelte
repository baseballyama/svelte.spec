<script>
	import Child from './Child.svelte';
	let a = $state(6);
	let b = $state(3);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([2]);
	let os = $state([{ id: 4, t: 'cd' }, { id: 6, t: 'x y' }, { id: 1, t: 'b' }, { id: 2, t: 'q' }]);
	let o = $state({ id: 3, t: 'cd' });
	let tag = $state('section');
	const steps = [
		() => { b = 6; xs = [5]; os = [{ id: 4, t: 'x y' }, { id: 6, t: 'x y' }]; o = { id: 8, t: 'x y' }; tag = 'span'; },
		() => { a = 9; b = 5; f = false; xs = [6, 3, 1]; os = [{ id: 4, t: 'x y' }, { id: 6, t: 'q' }]; },
		() => { a = 1; b = 4; s = 'q'; xs = [6, 8, 7]; os = [{ id: 4, t: 'cd' }, { id: 9, t: 'n' }, { id: 6, t: 'x y' }]; },
		() => { xs = [7, 8, 6]; o = null; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div><Child x={b} y={s}>{#snippet row(n)}<i>{n}</i>{/snippet}</Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
