<script>
	import { getAllContexts, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	onDestroy(() => console.log('teardown 2.0.0.1 0 ' + (document.getElementById('m2.0.0.1') !== null)));
	console.log('keys 2.0.0.1 1 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 2.0.0.1 2 ' + (document.getElementById('m2.0.0.1') !== null)));
	const alts6 = [C15, C16, C17];
	let D6 = $derived(st.s6 == null ? null : alts6[st.s6]);
</script>

<i id="m2.0.0.1"></i>
<D6 />
