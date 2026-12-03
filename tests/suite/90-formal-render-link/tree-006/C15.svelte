<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C16 from './C16.svelte';
	setContext('a', 4);
</script>

<i id="m1.0.0"></i>
{#if st.s7 === 0}<C16 />{/if}
