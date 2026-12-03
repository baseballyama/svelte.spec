<script>
	let a = $state(7);
	let b = $state(6);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([6, 5, 2, 4]);
	let os = $state([{ id: 3, t: 'b' }, { id: 4, t: 'x y' }, { id: 6, t: 'cd' }, { id: 1, t: 'x y' }]);
	let o = $state({ id: 2, t: 'cd' });
	let tag = $state('div');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { s = 'cd'; os = [{ id: 1, t: 'cd' }, { id: 3, t: 'cd' }, { id: 4, t: 'b' }]; },
		() => { a = 6; s = 'a'; xs = [8, 7, 6]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'a' }, { id: 4, t: 'b' }, { id: 1, t: 'cd' }]; o = { id: 7, t: 'x y' }; tag = null; },
		() => { a = 0; b = 1; s = 'cd'; xs = [6, 4, 5, 3]; os = [{ id: 3, t: 'a' }, { id: 9, t: 'cd' }]; },
		() => { b = 7; s = 'a'; xs = [6, 4, 5]; o = { id: 7, t: 'cd' }; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:body onclick={H('body', true)} />
<output><div onclick={H('d', true)}><section onclick={H('c', f)}><span>{!f}</span><b>b</b>{#if b % 3 % 2 === 0}<em onclick={H('e', false)}>e</em>{:else}<u>u</u>{/if}</section><p onclick={H('p', f)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
