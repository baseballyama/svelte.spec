<script>
	import { getAllContexts, getContext, hasContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	console.log('keys 1.0.0.1 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 1.0.0.1 1 ' + String(getContext('c')));
	console.log('had 1.0.0.1 2 ' + hasContext('b'));
	onDestroy(() => console.log('teardown 1.0.0.1 3 ' + (document.getElementById('m1.0.0.1') !== null)));
	onMount(() => {
		console.log('run 1.0.0.1 4');
		return () => console.log('teardown 1.0.0.1 4 ' + (document.getElementById('m1.0.0.1') !== null));
	});
	$effect(() => {
		console.log('run 1.0.0.1 5');
		return () => console.log('teardown 1.0.0.1 5 ' + (document.getElementById('m1.0.0.1') !== null));
	});
	const alts2 = [C6, C7];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m1.0.0.1"></i>
<D2 />
