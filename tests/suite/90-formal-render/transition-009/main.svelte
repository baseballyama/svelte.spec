<script>
	let a = $state(9);
	let b = $state(7);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([3, 1, 4, 2]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('b');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { b = 4; s = 'a'; xs = [5, 3]; o = { id: 4, t: 'cd' }; tag = 'div'; },
		() => { a = 2; b = 8; s = 'q'; f = false; xs = [5]; os = [{ id: 5, t: 'b' }, { id: 2, t: 'cd' }]; o = { id: 2, t: 'a' }; },
	];
	let step = 0;
</script>

<output><div>{#if !f}<p transition:fade_|global>{f}</p>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
