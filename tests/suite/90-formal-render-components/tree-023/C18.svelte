<script>
	import { hasContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C19 from './C19.svelte';
	setContext('a', 9);
	console.log('had 1.0.0 1 ' + hasContext('a'));
	setContext('a', 1);
	console.log('init 1.0.0 3');
	setContext('c', 8);
</script>

<i id="m1.0.0"></i>
{#if st.s6 === 0}<C19 />{/if}
