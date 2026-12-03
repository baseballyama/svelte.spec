<script>
	import { getAllContexts, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	$effect(() => {
		console.log('run 0.0.1.1 0');
		return () => console.log('teardown 0.0.1.1 0 ' + (document.getElementById('m0.0.1.1') !== null));
	});
	console.log('keys 0.0.1.1 1 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 0.0.1.1 2');
	});
	onMount(() => {
		console.log('run 0.0.1.1 3');
	});
	onDestroy(() => console.log('teardown 0.0.1.1 4 ' + (document.getElementById('m0.0.1.1') !== null)));
	$effect(() => {
		console.log('run 0.0.1.1 5');
		return () => console.log('teardown 0.0.1.1 5 ' + (document.getElementById('m0.0.1.1') !== null));
	});
	const alts2 = [C7, C8];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m0.0.1.1"></i>
<D2 />
