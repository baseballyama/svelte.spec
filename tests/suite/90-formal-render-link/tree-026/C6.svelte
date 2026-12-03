<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	setContext('c', 7);
</script>

<i id="m1"></i>
{#if st.s1 === 0}<C7 />{/if}
