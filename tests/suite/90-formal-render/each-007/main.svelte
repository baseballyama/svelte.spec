<script>
	let a = $state(8);
	let b = $state(8);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([2]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 6, t: 'b' }, { id: 1, t: 'x y' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 4; s = 'cd'; os = [{ id: 5, t: 'a' }]; o = { id: 9, t: 'a' }; tag = 'span'; },
		() => { s = 'q'; xs = [3, 5, 2]; os = [{ id: 3, t: 'q' }, { id: 1, t: 'x y' }]; o = null; },
	];
	let step = 0;
</script>

<output><ul>{#each os as { id, t }, i (id)}<li data-id={id}>{t}:{i}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
