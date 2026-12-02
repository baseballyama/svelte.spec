<script>
	import Child from './Child.svelte';
	let a = $state(9);
	let b = $state(9);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([]);
	let o = $state({ id: 8, t: 'cd' });
	let tag = $state('b');
	const steps = [
		() => { a = 5; s = 'q'; f = true; xs = [6, 5, 4]; os = [{ id: 6, t: 'q' }, { id: 4, t: 'a' }, { id: 1, t: 'x y' }, { id: 3, t: 'b' }]; tag = null; },
		() => { a = 3; b = 5; s = 'cd'; f = false; xs = [6, 7, 8]; os = [{ id: 6, t: 'q' }]; o = { id: 5, t: 'q' }; },
		() => { b = 4; f = true; xs = [6, 7]; os = [{ id: 6, t: 'b' }, { id: 2, t: 'b' }]; o = { id: 7, t: 'q' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div><Child x={a + 2}>{#snippet row(n)}<i>{n}</i>{/snippet}<b>{b > 5}</b></Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
