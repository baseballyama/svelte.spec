<script>
	let a = $state(0);
	let b = $state(2);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([6]);
	let os = $state([{ id: 4, t: 'cd' }]);
	let o = $state({ id: 8, t: 'x y' });
	let tag = $state('b');
	const steps = [
		() => { a = 1; s = 'cd'; o = { id: 4, t: 'x y' }; },
		() => { b = 5; xs = [6, 7]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'cd' }]; tag = 'span'; },
		() => { a = 8; xs = [6]; tag = null; },
	];
	let step = 0;
</script>

<output><ul>{#each os as { id, t }, i}<li data-id={id}>{t}:{i}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
