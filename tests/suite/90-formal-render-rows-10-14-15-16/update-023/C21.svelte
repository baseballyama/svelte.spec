<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C22 from './C22.svelte';
	import C27 from './C27.svelte';
	onMount(() => {
		console.log('run 2.1 0');
		return () => console.log('teardown 2.1 0 ' + (document.getElementById('m2.1') !== null));
	});
</script>

<i id="m2.1"></i>
{#if st.s7 === 0}<C22 />{/if}
<C27 />
