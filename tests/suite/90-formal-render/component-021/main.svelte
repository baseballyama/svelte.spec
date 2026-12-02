<script>
	import Child from './Child.svelte';
	let a = $state(8);
	let b = $state(0);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([2, 4, 5, 3, 1]);
	let os = $state([{ id: 5, t: 'q' }, { id: 3, t: 'q' }, { id: 6, t: 'q' }, { id: 4, t: 'cd' }, { id: 1, t: 'b' }]);
	let o = $state({ id: 2, t: 'q' });
	let tag = $state('section');
	const steps = [
		() => { xs = [7, 8, 2]; os = [{ id: 6, t: 'x y' }, { id: 4, t: 'cd' }, { id: 5, t: 'b' }, { id: 3, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 4, t: 'q' }; tag = 'b'; },
		() => { a = 7; s = 'b'; f = true; xs = [7, 8]; os = [{ id: 3, t: 'q' }, { id: 6, t: 'x y' }, { id: 5, t: 'b' }, { id: 4, t: 'x y' }, { id: 9, t: 'q' }]; o = { id: 8, t: 'a' }; tag = 'section'; },
		() => { a = 9; b = 6; xs = [4]; os = [{ id: 3, t: 'q' }, { id: 6, t: 'b' }, { id: 4, t: 'b' }, { id: 5, t: 'b' }]; },
	];
	let step = 0;
</script>

<output><div><Child x={xs.length}><b>{b % 3}</b></Child></div></output>
<button onclick={() => steps[step++]()}>next</button>
