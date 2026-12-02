<script>
	import Child from './Child.svelte';
	let a = $state(9);
	let b = $state(5);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([6]);
	let os = $state([{ id: 5, t: 'x y' }, { id: 6, t: 'x y' }, { id: 2, t: 'cd' }, { id: 4, t: 'x y' }, { id: 1, t: 'b' }]);
	let o = $state({ id: 2, t: 'b' });
	let tag = $state(null);
	const steps = [
		() => { a = 3; os = [{ id: 4, t: 'a' }, { id: 3, t: 'cd' }, { id: 2, t: 'b' }, { id: 5, t: 'cd' }, { id: 6, t: 'x y' }]; o = null; },
		() => { a = 0; os = [{ id: 4, t: 'a' }, { id: 3, t: 'cd' }, { id: 2, t: 'b' }]; tag = 'svg'; },
		() => { b = 7; s = 'b'; f = false; os = [{ id: 4, t: 'q' }, { id: 9, t: 'n' }, { id: 3, t: 'cd' }]; },
	];
	let step = 0;
</script>

<output><div><Child x={a * 2} y={'m n'}>{#snippet row(n)}<i>{n}</i>{/snippet}<b>{s + '!'}</b></Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
