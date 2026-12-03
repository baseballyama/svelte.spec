<script>
	let a = $state(4);
	let b = $state(1);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([6]);
	let os = $state([{ id: 4, t: 'cd' }, { id: 3, t: 'q' }, { id: 2, t: 'a' }, { id: 5, t: 'cd' }]);
	let o = $state({ id: 7, t: 'cd' });
	let tag = $state('svg');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { a = 0; b = 3; s = 'b'; f = true; xs = [7, 6]; os = [{ id: 3, t: 'q' }, { id: 9, t: 'n' }, { id: 4, t: 'cd' }]; tag = 'div'; },
		() => { a = 4; f = false; xs = [8, 6, 7]; os = [{ id: 2, t: 'q' }, { id: 6, t: 'x y' }, { id: 3, t: 'a' }]; tag = 'svg'; },
		() => { b = 6; xs = [8, 7, 6]; os = [{ id: 2, t: 'x y' }, { id: 6, t: 'x y' }]; o = null; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div>{#if !f}<p transition:fade_><b>{xs.length % 2 === 0}</b></p>{:else}<span transition:fade_>alt</span>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
