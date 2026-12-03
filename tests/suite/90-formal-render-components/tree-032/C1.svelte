<script>
	import { getAllContexts, getContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C6 from './C6.svelte';
	console.log('got 0.0 0 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 0.0 1');
	});
	console.log('init 0.0 2');
	setContext('a', 3);
	console.log('keys 0.0 4 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.0 5 ' + (document.getElementById('m0.0') !== null)));
	const alts1 = [C3, C6];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.0"></i>
<C2 />
<D1 />
