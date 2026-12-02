<script>
	import Child from './Child.svelte';
	let a = $state(7);
	let b = $state(5);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([4, 5, 3, 1, 6]);
	let os = $state([{ id: 3, t: 'a' }, { id: 2, t: 'q' }]);
	let o = $state({ id: 6, t: 'b' });
	let tag = $state('span');
	const steps = [
		() => { f = true; xs = [5, 1, 4, 7, 3]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'q' }, { id: 3, t: 'a' }]; o = null; },
		() => { f = false; xs = [8, 7, 5]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'q' }]; o = { id: 7, t: 'cd' }; },
		() => { a = 3; s = 'cd'; f = true; xs = [7, 8]; os = [{ id: 2, t: 'q' }, { id: 9, t: 'n' }]; o = null; tag = 'svg'; },
		() => { a = 2; s = 'b'; f = false; },
	];
	let step = 0;
</script>

<output><div><Child x={b % 3}><b>{xs.length}</b></Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
