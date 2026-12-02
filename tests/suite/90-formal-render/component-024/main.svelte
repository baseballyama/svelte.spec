<script>
	import Child from './Child.svelte';
	let a = $state(7);
	let b = $state(1);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([6, 5, 4, 3, 1]);
	let os = $state([{ id: 3, t: 'cd' }, { id: 4, t: 'x y' }, { id: 1, t: 'x y' }, { id: 6, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 5; s = 'x y'; xs = [5, 7, 4, 8, 6]; os = [{ id: 1, t: 'cd' }]; o = { id: 7, t: 'b' }; },
		() => { a = 7; b = 5; s = 'a'; xs = [7, 4, 5]; os = [{ id: 2, t: 'b' }]; o = null; },
	];
	let step = 0;
</script>

<output><div><Child x={b % 3} y={f ? undefined : a > 4 ? 'big' : 'small'}>{#snippet row(n)}<i>{n}</i>{/snippet}<b>{b % 3}</b></Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
