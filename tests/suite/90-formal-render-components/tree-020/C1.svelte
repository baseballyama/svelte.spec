<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C5 from './C5.svelte';
	setContext('a', 2);
	setContext('c', 8);
	onDestroy(() => console.log('teardown 0.0 2 ' + (document.getElementById('m0.0') !== null)));
	console.log('had 0.0 3 ' + hasContext('c'));
	console.log('had 0.0 4 ' + hasContext('c'));
	const alts1 = [C2, C5];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.0"></i>
<D1 />
