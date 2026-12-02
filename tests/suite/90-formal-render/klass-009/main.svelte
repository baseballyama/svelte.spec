<script>
	let a = $state(8);
	let b = $state(6);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 4, t: 'a' }]);
	let o = $state({ id: 6, t: 'cd' });
	let tag = $state('svg');
	const steps = [
		() => { s = 'q'; xs = [6, 3, 4, 5]; os = [{ id: 4, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 1, t: 'b' }; tag = 'b'; },
		() => { b = 7; s = 'a'; f = true; xs = [1, 4, 3]; o = { id: 6, t: 'a' }; },
		() => { a = 5; b = 6; o = { id: 3, t: 'b' }; tag = 'span'; },
	];
	let step = 0;
</script>

<output><span class="p {f ? 'on' : 'off'}" class:big={f}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
