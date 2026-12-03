<script>
	let a = $state(5);
	let b = $state(5);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 2, t: 'cd' }, { id: 4, t: 'b' }, { id: 5, t: 'b' }]);
	let o = $state({ id: 1, t: 'a' });
	let tag = $state('section');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { a = 2; os = []; },
		() => { a = 4; os = [{ id: 3, t: 'cd' }, { id: 1, t: 'x y' }]; o = null; },
		() => { a = 3; b = 9; f = true; os = [{ id: 1, t: 'q' }, { id: 3, t: 'cd' }]; },
		() => { a = 9; f = false; xs = [6, 2]; o = { id: 4, t: 'a' }; },
	];
	let step = 0;
</script>

<output><div>{#if !f}<p transition:fade_><span>{s}</span></p>{:else}<span transition:fade_|global>alt</span>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
