<script>
	import { getContext, hasContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	console.log('got 0.0.0.1 0 ' + String(getContext('c')));
	console.log('had 0.0.0.1 1 ' + hasContext('c'));
	console.log('had 0.0.0.1 2 ' + hasContext('b'));
	onDestroy(() => console.log('teardown 0.0.0.1 3 ' + (document.getElementById('m0.0.0.1') !== null)));
	const alts2 = [C4, C5, C6];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m0.0.0.1"></i>
<D2 />
<C7 />
