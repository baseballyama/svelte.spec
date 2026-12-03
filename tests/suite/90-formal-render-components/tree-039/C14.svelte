<script>
	import { st } from './state.svelte.js';
	let { sn6_0, sn6_1 } = $props();
</script>

<i id="m1.0.0"></i>
{@render (st.s6 == null ? null : [sn6_0, sn6_1][st.s6])?.()}
