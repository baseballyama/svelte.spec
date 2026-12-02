<script>
	let a = $state(8);
	let b = $state(4);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([5, 3, 2]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { xs = [7, 3, 5]; },
		() => { b = 3; s = 'cd'; f = true; xs = [7, 8]; },
	];
	let step = 0;
</script>

<output><div>{#await s then v}<span>{v + ''}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
