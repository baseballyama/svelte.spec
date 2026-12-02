<script>
	import Child from './Child.svelte';
	let a = $state(2);
	let b = $state(3);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([2, 3]);
	let os = $state([{ id: 2, t: 'b' }, { id: 6, t: 'a' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 0; b = 9; s = 'b'; xs = [7, 2]; os = [{ id: 2, t: 'b' }]; tag = 'div'; },
		() => { b = 7; xs = [2, 8, 7]; os = [{ id: 2, t: 'q' }, { id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<output><div><Child x={a + 2} y={f ? undefined : 'z'}>{#snippet row(n)}<i>{n}</i>{/snippet}<b>{a * 2 > 5}</b></Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
