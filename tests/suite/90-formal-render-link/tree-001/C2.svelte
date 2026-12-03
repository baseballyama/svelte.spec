<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	let { sn0_0, sn0_1 } = $props();
	setContext('b', 2);
	setContext('b', 7);
</script>

<i id="m0.0"></i>
<C3 />
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
