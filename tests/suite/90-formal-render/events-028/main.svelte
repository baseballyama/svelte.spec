<script>
	let a = $state(3);
	let b = $state(6);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([6, 1, 5, 2, 4]);
	let os = $state([{ id: 3, t: 'a' }, { id: 5, t: 'cd' }, { id: 1, t: 'a' }, { id: 2, t: 'q' }, { id: 4, t: 'b' }]);
	let o = $state(null);
	let tag = $state('svg');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { a = 2; b = 4; xs = [4, 3, 2, 1]; os = [{ id: 6, t: 'q' }, { id: 3, t: 'a' }]; tag = 'div'; },
		() => { b = 9; xs = [2, 4, 1, 3, 7]; os = [{ id: 1, t: 'cd' }, { id: 2, t: 'cd' }, { id: 6, t: 'b' }, { id: 5, t: 'cd' }, { id: 3, t: 'x y' }]; o = { id: 4, t: 'x y' }; },
		() => { b = 0; s = 'a'; xs = [1, 4, 7, 8, 2]; os = [{ id: 4, t: 'x y' }, { id: 5, t: 'b' }, { id: 2, t: 'b' }, { id: 1, t: 'cd' }, { id: 3, t: 'a' }]; tag = null; },
		() => { b = 7; xs = [4, 7, 8, 1]; os = [{ id: 5, t: 'q' }, { id: 9, t: 'n' }, { id: 1, t: 'x y' }, { id: 3, t: 'a' }, { id: 2, t: 'q' }, { id: 4, t: 'q' }]; o = null; tag = 'div'; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} />
<output><div onclick={H('d', f)}><section onclick={H('c', true)}><span>{'m n'}</span><b>b</b>{#if b + 1 > 3}<em onclick={H('e', a > 4)}>e</em>{:else}<u>u</u>{/if}</section><p onclick={H('p', true)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
