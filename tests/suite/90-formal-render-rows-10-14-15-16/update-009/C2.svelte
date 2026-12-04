<script>
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
</script>

<i id="m0.0"></i>
{#if st.s0 === 0}<C3 />{/if}
<C4 />
