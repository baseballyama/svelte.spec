<script>
	import { getContext, hasContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C16 from './C16.svelte';
	onMount(() => {
		console.log('run 2.0 0');
	});
	console.log('got 2.0 1 ' + String(getContext('c')));
	console.log('had 2.0 2 ' + hasContext('c'));
	onMount(() => {
		console.log('run 2.0 3');
		return () => console.log('teardown 2.0 3 ' + (document.getElementById('m2.0') !== null));
	});
</script>

<i id="m2.0"></i>
<C12 />
{#if st.s5 === 0}<C16 />{/if}
