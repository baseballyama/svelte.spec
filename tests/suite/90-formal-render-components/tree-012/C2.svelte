<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	console.log('got 0.0.0 0 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 0.0.0 1');
	});
	console.log('keys 0.0.0 2 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.0.0 3');
		return () => console.log('teardown 0.0.0 3 ' + (document.getElementById('m0.0.0') !== null));
	});
	const alts1 = [C4, C5, C6];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.0.0"></i>
<C3 />
<D1 />
