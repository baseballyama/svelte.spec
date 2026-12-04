<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C24 from './C24.svelte';
	import C25 from './C25.svelte';
	setContext('b', 4);
	console.log('had 2.1.1.0 1 ' + hasContext('b'));
	onDestroy(() => console.log('teardown 2.1.1.0 2 ' + (document.getElementById('m2.1.1.0') !== null)));
	const alts8 = [C24, C25];
	let D8 = $derived(st.s8 == null ? null : alts8[st.s8]);
</script>

<i id="m2.1.1.0"></i>
<D8 />
