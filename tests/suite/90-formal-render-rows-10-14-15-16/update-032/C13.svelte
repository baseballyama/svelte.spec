<script>
	import { st } from './state.svelte.js';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
</script>

<i id="m1.1.0"></i>
<C14 />
{#if st.s4 === 0}<C15 />{/if}
