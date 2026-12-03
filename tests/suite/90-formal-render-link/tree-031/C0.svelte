<script>
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
</script>

<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
{#if st.s1 === 0}<C3 />{/if}
