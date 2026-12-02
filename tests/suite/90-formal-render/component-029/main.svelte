<script>
	import Child from './Child.svelte';
	let a = $state(9);
	let b = $state(5);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([6, 1]);
	let os = $state([]);
	let o = $state({ id: 2, t: 'b' });
	let tag = $state('svg');
	const steps = [
		() => { a = 1; s = 'q'; xs = [1, 6]; o = { id: 6, t: 'cd' }; tag = 'div'; },
		() => { a = 9; xs = [6, 1, 7]; o = { id: 3, t: 'cd' }; },
		() => { a = 1; b = 6; s = 'a'; xs = [4, 2, 6, 3, 1]; tag = 'span'; },
		() => { b = 9; s = 'cd'; xs = [6, 2, 7, 4]; o = null; },
	];
	let step = 0;
</script>

<output><div><Child x={b % 3} y={a % 3 > 4 ? 'big' : 'small'}>{#snippet row(n)}<i>{n}</i>{/snippet}<b>{s + '!'}</b></Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
