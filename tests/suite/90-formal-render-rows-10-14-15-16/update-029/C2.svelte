<script>
	import { st } from './state.svelte.js';
	let { sn0_0, sn0_1 } = $props();
</script>

<i id="m0.0"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
