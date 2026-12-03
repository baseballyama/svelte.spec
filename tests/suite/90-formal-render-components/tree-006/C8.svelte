<script>
	import { getAllContexts, getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	let { sn3_0, sn3_1 } = $props();
	console.log('got 1.0.0 0 ' + String(getContext('b')));
	console.log('keys 1.0.0 1 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m1.0.0"></i>
{@render (st.s3 == null ? null : [sn3_0, sn3_1][st.s3])?.()}
<C11 />
