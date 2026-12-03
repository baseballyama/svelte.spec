<script>
	import { hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	let { sn1_0, sn1_1, sn1_2 } = $props();
	console.log('had 2 0 ' + hasContext('b'));
</script>

<i id="m2"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1, sn1_2][st.s1])?.()}
