<script>
	let a = $state(6);
	let b = $state(5);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([1, 5, 3, 2, 4]);
	let os = $state([{ id: 5, t: 'b' }, { id: 3, t: 'b' }, { id: 2, t: 'a' }, { id: 1, t: 'x y' }]);
	let o = $state({ id: 7, t: 'b' });
	let tag = $state('section');
	const steps = [
		() => { a = 7; b = 0; s = 'cd'; xs = [1, 7, 8]; os = [{ id: 5, t: 'b' }, { id: 9, t: 'n' }]; o = { id: 3, t: 'x y' }; },
		() => { a = 5; b = 7; s = 'b'; xs = [1]; o = { id: 1, t: 'a' }; },
		() => { a = 7; b = 9; xs = [1, 7]; os = [{ id: 6, t: 'b' }, { id: 2, t: 'q' }, { id: 1, t: 'q' }, { id: 3, t: 'x y' }, { id: 5, t: 'cd' }]; o = { id: 1, t: 'cd' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x, i}<li>{x}:{i}</li>{xs.length % 2 === 0}{:else}<li>none</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
