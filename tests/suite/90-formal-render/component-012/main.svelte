<script>
	import Child from './Child.svelte';
	let a = $state(4);
	let b = $state(1);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([5, 3, 4, 1, 2]);
	let os = $state([{ id: 3, t: 'x y' }, { id: 2, t: 'x y' }, { id: 5, t: 'b' }, { id: 1, t: 'a' }, { id: 4, t: 'cd' }]);
	let o = $state({ id: 6, t: 'cd' });
	let tag = $state('b');
	const steps = [
		() => { a = 0; s = 'a'; xs = [5, 4, 7, 3]; os = [{ id: 2, t: 'cd' }, { id: 4, t: 'x y' }, { id: 5, t: 'b' }, { id: 3, t: 'x y' }, { id: 1, t: 'a' }]; o = null; tag = 'span'; },
		() => { a = 5; s = 'q'; f = false; xs = [5, 4]; os = [{ id: 3, t: 'x y' }, { id: 5, t: 'b' }, { id: 2, t: 'cd' }, { id: 4, t: 'x y' }]; o = { id: 7, t: 'b' }; tag = 'svg'; },
		() => { a = 4; s = 'b'; os = [{ id: 1, t: 'a' }, { id: 6, t: 'a' }, { id: 3, t: 'cd' }]; o = { id: 9, t: 'b' }; tag = 'div'; },
		() => { b = 4; xs = [5]; os = [{ id: 3, t: 'cd' }, { id: 6, t: 'b' }, { id: 1, t: 'a' }, { id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<output><div><Child x={b % 3} /></div></output>
<button onclick={() => steps[step++]()}>next</button>
