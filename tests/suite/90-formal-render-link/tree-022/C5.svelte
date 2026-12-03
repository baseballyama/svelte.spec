<script>
	import { st } from './state.svelte.js';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
</script>

<i id="m0.0.1"></i>
{#if st.s2 === 0}<C6 />{/if}
{#if st.s3 === 0}<C7 />{/if}
