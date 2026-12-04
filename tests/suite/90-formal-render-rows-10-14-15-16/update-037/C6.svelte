<script>
	import { getAllContexts, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	let { sn2_0, sn2_1, sn2_2 } = $props();
	setContext('a', 6);
	console.log('keys 0.0.1 1 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 0.0.1 2 ' + [...getAllContexts().keys()].join(','));
	setContext('c', 5);
</script>

<i id="m0.0.1"></i>
{@render (st.s2 == null ? null : [sn2_0, sn2_1, sn2_2][st.s2])?.()}
