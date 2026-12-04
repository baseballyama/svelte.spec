<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	let { sn9_0, sn9_1 } = $props();
	setContext('b', 3);
</script>

<i id="m2.0.0"></i>
{@render (st.s9 == null ? null : [sn9_0, sn9_1][st.s9])?.()}
