<script>
	import { st } from './state.svelte.js';
	let { sn1_0, sn1_1, sn1_2 } = $props();
</script>

<i id="m0.0.0"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1, sn1_2][st.s1])?.()}
