<script>
	import Child from './Child.svelte';
	let a = $state(7);
	let b = $state(7);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([6, 2, 4, 1, 5]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 2, t: 'a' }, { id: 6, t: 'q' }, { id: 3, t: 'cd' }, { id: 4, t: 'q' }]);
	let o = $state(null);
	let tag = $state('svg');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { a = 8; s = 'cd'; xs = [6, 7, 2]; os = [{ id: 1, t: 'cd' }]; o = { id: 5, t: 'q' }; },
		() => { b = 2; s = 'b'; xs = [7, 6]; os = [{ id: 1, t: 'cd' }, { id: 9, t: 'n' }]; },
		() => { s = 'x y'; f = true; xs = [7]; os = [{ id: 1, t: 'x y' }]; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} />
<output><div onclick={H('d', a > 4)}><section onclick={H('c', a > 4)}><span onclick={H('s', false)}>{xs.length % 2 === 0}</span><b>b</b>{#if f}<em onclick={H('e', false)}>e</em>{:else}<u>u</u>{/if}</section><p onclick={H('p', true)}>p</p>{#if f}<Child l="ka" />{/if}<Child l="kb" /></div></output>
<button onclick={() => steps[step++]()}>next</button>
