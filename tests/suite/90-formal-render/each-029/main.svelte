<script>
	let a = $state(2);
	let b = $state(3);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([6, 2, 3, 4]);
	let os = $state([{ id: 5, t: 'x y' }, { id: 2, t: 'b' }, { id: 1, t: 'a' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { b = 7; os = [{ id: 2, t: 'q' }, { id: 5, t: 'x y' }, { id: 9, t: 'n' }]; o = { id: 3, t: 'a' }; tag = 'section'; },
		() => { s = 'q'; f = true; xs = [6, 3, 4]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'x y' }, { id: 5, t: 'x y' }]; tag = 'b'; },
		() => { a = 1; s = 'a'; xs = [6, 3, 7, 4, 8]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'x y' }]; o = { id: 6, t: 'a' }; },
	];
	let step = 0;
</script>

<output><ul>{#each os as { id, t }, i (id)}<li data-id={id}>{t}:{i}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
