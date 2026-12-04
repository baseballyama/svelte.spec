<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C48 from './C48.svelte';
	setContext('b', 5);
	onMount(() => {
		console.log('run 1.2 1');
		return () => console.log('teardown 1.2 1 ' + (document.getElementById('m1.2') !== null));
	});
</script>

<i id="m1.2"></i>
{#if st.s15 === 0}<C48 />{/if}
