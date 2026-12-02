<script>
	import Child from './Child.svelte';
	let a = $state(0);
	let b = $state(7);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([3, 4, 5, 6]);
	let os = $state([{ id: 4, t: 'q' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { a = 2; f = false; xs = []; os = [{ id: 9, t: 'n' }, { id: 4, t: 'q' }]; tag = 'section'; },
		() => { b = 2; f = true; xs = [2, 5, 4]; os = [{ id: 9, t: 'b' }]; o = { id: 4, t: 'cd' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div><Child x={a * 2} y={f ? undefined : xs.length > 4 ? 'big' : 'small'}>{#snippet row(n)}<i>{n}</i>{/snippet}<b>{s}</b></Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
