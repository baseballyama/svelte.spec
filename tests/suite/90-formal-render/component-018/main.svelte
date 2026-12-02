<script>
	import Child from './Child.svelte';
	let a = $state(1);
	let b = $state(7);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([5, 4, 3, 1, 2]);
	let os = $state([{ id: 4, t: 'x y' }, { id: 3, t: 'a' }, { id: 6, t: 'cd' }, { id: 5, t: 'a' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { a = 4; s = 'x y'; f = false; xs = [5, 1, 3, 4, 6]; os = [{ id: 4, t: 'b' }, { id: 9, t: 'n' }]; },
		() => { b = 1; f = true; xs = [7, 8, 5, 3, 1]; os = [{ id: 4, t: 'x y' }, { id: 6, t: 'b' }, { id: 2, t: 'cd' }, { id: 3, t: 'cd' }]; tag = 'div'; },
		() => { a = 3; b = 7; f = false; xs = [7]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'x y' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div><Child x={xs.length} y={xs.length > 4 ? 'big' : 'small'}><b>{b * 2}</b></Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
