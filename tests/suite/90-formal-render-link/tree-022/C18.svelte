<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C19 from './C19.svelte';
	import C20 from './C20.svelte';
	setContext('a', 4);
	setContext('a', 6);
	setContext('a', 4);
	setContext('b', 9);
	setContext('a', 7);
</script>

<i id="m0.2.0"></i>
{#if st.s7 === 0}<C19 />{/if}
<C20 />
