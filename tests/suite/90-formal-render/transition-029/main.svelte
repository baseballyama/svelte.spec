<script>
	let a = $state(8);
	let b = $state(4);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([1, 6, 4, 5, 3]);
	let os = $state([{ id: 5, t: 'q' }, { id: 1, t: 'cd' }, { id: 6, t: 'q' }, { id: 2, t: 'x y' }, { id: 4, t: 'a' }]);
	let o = $state({ id: 8, t: 'cd' });
	let tag = $state('section');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { a = 2; b = 7; f = true; xs = [4, 6, 8, 7, 1]; os = [{ id: 1, t: 'q' }, { id: 6, t: 'q' }, { id: 2, t: 'a' }, { id: 9, t: 'n' }, { id: 5, t: 'cd' }, { id: 4, t: 'a' }]; },
		() => { a = 4; b = 1; xs = [1, 2]; os = [{ id: 2, t: 'a' }, { id: 4, t: 'a' }, { id: 9, t: 'cd' }, { id: 6, t: 'q' }, { id: 1, t: 'q' }, { id: 5, t: 'x y' }]; o = { id: 6, t: 'cd' }; tag = null; },
		() => { os = [{ id: 9, t: 'x y' }, { id: 2, t: 'a' }, { id: 6, t: 'q' }, { id: 4, t: 'a' }]; o = { id: 2, t: 'q' }; },
	];
	let step = 0;
</script>

<output><div>{#if xs.length > 4}<p transition:fade_>{b * 2}</p>{:else}<span transition:fade_|global>alt</span>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
