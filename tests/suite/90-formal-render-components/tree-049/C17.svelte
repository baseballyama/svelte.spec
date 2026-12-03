<script>
	import { st } from './state.svelte.js';
	import C18 from './C18.svelte';
	console.log('init 1.1.0.1 0');
</script>

<i id="m1.1.0.1"></i>
{#if st.s6 === 0}<C18 />{/if}
