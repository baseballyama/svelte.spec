<script>
	let a = $state(2);
	let b = $state(5);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([4, 3, 6, 1, 2]);
	let os = $state([{ id: 1, t: 'x y' }, { id: 3, t: 'q' }, { id: 2, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('section');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { a = 6; b = 9; xs = [7, 3, 4]; os = [{ id: 3, t: 'q' }, { id: 9, t: 'n' }, { id: 1, t: 'b' }, { id: 2, t: 'cd' }]; },
		() => { a = 5; b = 0; f = true; xs = [7]; os = [{ id: 4, t: 'x y' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div>{#if f}<p transition:fade_|global>{'m n'}</p>{:else}<span transition:fade_|global>alt</span>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
