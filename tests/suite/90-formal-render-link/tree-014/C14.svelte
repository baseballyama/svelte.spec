<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	setContext('b', 1);
</script>

<i id="m2.0.0.0"></i>
{#if st.s5 === 0}<C15 />{/if}
{#if st.s6 === 0}<C16 />{/if}
