<script>
	import { hasContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	console.log('init 0 0');
	setContext('c', 5);
	console.log('had 0 2 ' + hasContext('b'));
	setContext('a', 1);
	onMount(() => {
		console.log('run 0 4');
	});
</script>

<i id="m0"></i>
{#if st.s0 === 0}<C2 />{/if}
