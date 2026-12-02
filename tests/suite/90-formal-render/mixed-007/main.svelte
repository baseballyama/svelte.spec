<script>
	let a = $state(1);
	let b = $state(4);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([3, 2, 5, 1]);
	let os = $state([{ id: 5, t: 'b' }]);
	let o = $state({ id: 3, t: 'cd' });
	let tag = $state('section');
	const steps = [
		() => { a = 5; b = 1; s = 'cd'; xs = [3, 7, 2]; os = [{ id: 5, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 6, t: 'b' }; tag = 'span'; },
		() => { a = 2; b = 0; s = 'q'; f = false; xs = [2, 3, 7]; },
		() => { a = 8; b = 2; xs = [7, 8, 3, 2]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div><div><div>x{b % 2 === 0}</div></div>{#key b}<div>w{!f}</div>{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
