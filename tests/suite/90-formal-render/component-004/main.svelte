<script>
	import Child from './Child.svelte';
	let a = $state(2);
	let b = $state(4);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([2]);
	let os = $state([{ id: 4, t: 'b' }, { id: 6, t: 'x y' }, { id: 5, t: 'q' }]);
	let o = $state({ id: 2, t: 'q' });
	let tag = $state(null);
	const steps = [
		() => { a = 8; os = [{ id: 4, t: 'cd' }, { id: 5, t: 'cd' }, { id: 6, t: 'x y' }, { id: 9, t: 'n' }]; o = { id: 6, t: 'x y' }; tag = 'svg'; },
		() => { a = 2; b = 3; os = [{ id: 5, t: 'a' }, { id: 4, t: 'b' }]; o = { id: 1, t: 'x y' }; tag = null; },
		() => { xs = [8, 7, 2]; os = [{ id: 5, t: 'cd' }]; o = { id: 8, t: 'b' }; tag = 'section'; },
		() => { a = 0; b = 7; xs = [2, 7, 8]; os = [{ id: 5, t: 'cd' }, { id: 9, t: 'n' }]; o = { id: 8, t: 'cd' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div><Child x={a % 3} y={b * 2 > 4 ? 'big' : 'small'}>{#snippet row(n)}<i>{n}</i>{/snippet}</Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
