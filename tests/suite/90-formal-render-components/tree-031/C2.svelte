<script>
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
</script>

<i id="m1"></i>
{#if st.s1 === 0}<C3 />{/if}
