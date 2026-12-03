<script>
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C8 from './C8.svelte';
</script>

<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
<C8 />
