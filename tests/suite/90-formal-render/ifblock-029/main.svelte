<script>
	let a = $state(7);
	let b = $state(6);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([2, 4]);
	let os = $state([{ id: 4, t: 'x y' }, { id: 3, t: 'cd' }, { id: 1, t: 'cd' }, { id: 2, t: 'x y' }, { id: 5, t: 'x y' }]);
	let o = $state({ id: 1, t: 'q' });
	let tag = $state('svg');
	const steps = [
		() => { a = 8; s = 'cd'; },
		() => { xs = [2, 7, 8]; os = [{ id: 1, t: 'cd' }, { id: 4, t: 'x y' }, { id: 2, t: 'cd' }, { id: 3, t: 'cd' }]; o = { id: 4, t: 'x y' }; },
		() => { a = 7; b = 5; s = 'q'; xs = [7, 8, 2]; os = [{ id: 1, t: 'cd' }, { id: 2, t: 'cd' }, { id: 9, t: 'n' }, { id: 3, t: 'a' }, { id: 4, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output><div>{#if !f}<div><b>{s}</b></div>{:else if !f}w{b > 5}{:else}{s + '!'}{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
