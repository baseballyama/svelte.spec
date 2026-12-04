<script>
	import { getAllContexts, getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C26 from './C26.svelte';
	import C27 from './C27.svelte';
	console.log('keys 1.0.1 0 ' + [...getAllContexts().keys()].join(','));
	console.log('init 1.0.1 1');
	console.log('got 1.0.1 2 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 1.0.1 3 ' + (document.getElementById('m1.0.1') !== null)));
	const alts6 = [C26, C27];
	let D6 = $derived(st.s6 == null ? null : alts6[st.s6]);
</script>

<i id="m1.0.1"></i>
<D6 />
