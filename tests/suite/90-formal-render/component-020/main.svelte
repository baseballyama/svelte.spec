<script>
	import Child from './Child.svelte';
	let a = $state(4);
	let b = $state(4);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([2, 4]);
	let os = $state([{ id: 2, t: 'x y' }, { id: 6, t: 'b' }, { id: 4, t: 'cd' }, { id: 1, t: 'b' }, { id: 3, t: 'a' }]);
	let o = $state({ id: 2, t: 'cd' });
	let tag = $state('div');
	const steps = [
		() => { a = 5; b = 2; xs = [2]; os = [{ id: 1, t: 'x y' }, { id: 6, t: 'b' }, { id: 2, t: 'x y' }, { id: 4, t: 'cd' }]; tag = null; },
		() => { a = 6; b = 6; xs = [2, 7]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'cd' }, { id: 1, t: 'x y' }, { id: 2, t: 'x y' }, { id: 6, t: 'b' }]; tag = 'section'; },
		() => { a = 0; s = 'b'; xs = [2]; os = [{ id: 9, t: 'n' }]; o = { id: 8, t: 'a' }; tag = 'svg'; },
		() => { f = true; os = [{ id: 9, t: 'x y' }]; o = null; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div><Child x={a * 2} y={f ? undefined : 'z'}>{#snippet row(n)}<i>{n}</i>{/snippet}</Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
