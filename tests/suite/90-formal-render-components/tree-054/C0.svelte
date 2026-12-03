<script>
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C14 from './C14.svelte';
</script>

<i id="mr"></i>
<C1 />
{#if st.s5 === 0}<C14 />{/if}
