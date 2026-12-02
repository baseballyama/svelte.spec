<script>
	import Child from './Child.svelte';
	let a = $state(6);
	let b = $state(8);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([1, 6, 2]);
	let os = $state([{ id: 1, t: 'a' }]);
	let o = $state({ id: 4, t: 'x y' });
	let tag = $state(null);
	const steps = [
		() => { s = 'cd'; xs = [1]; os = [{ id: 1, t: 'x y' }, { id: 9, t: 'n' }]; o = { id: 3, t: 'x y' }; },
		() => { a = 1; b = 6; s = 'q'; xs = [7, 8, 1]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'x y' }]; o = { id: 6, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div><Child x={a * 2} y={f ? undefined : xs.length > 4 ? 'big' : 'small'}>{#snippet row(n)}<i>{n}</i>{/snippet}<b>{b % 3}</b></Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
