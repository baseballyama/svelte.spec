<script>
	let a = $state(4);
	let b = $state(0);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([2, 1, 5, 4]);
	let os = $state([{ id: 4, t: 'x y' }, { id: 1, t: 'x y' }, { id: 5, t: 'cd' }, { id: 6, t: 'b' }, { id: 3, t: 'b' }]);
	let o = $state({ id: 9, t: 'b' });
	let tag = $state('span');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { s = 'a'; xs = [2]; os = [{ id: 4, t: 'x y' }, { id: 1, t: 'x y' }, { id: 9, t: 'n' }]; tag = 'div'; },
		() => { xs = [3, 4, 6, 2, 5]; os = [{ id: 4, t: 'x y' }, { id: 1, t: 'cd' }]; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li transition:fade_>{x}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
