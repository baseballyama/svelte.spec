<script>
	import { hasContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	console.log('had 0.1.0 0 ' + hasContext('b'));
	onMount(() => {
		console.log('run 0.1.0 1');
	});
	console.log('had 0.1.0 2 ' + hasContext('a'));
	onMount(() => {
		console.log('run 0.1.0 3');
	});
</script>

<i id="m0.1.0"></i>
<C4 />
{#if st.s1 === 0}<C5 />{/if}
