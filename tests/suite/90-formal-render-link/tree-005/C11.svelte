<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	onMount(() => {
		console.log('run 0.2 0');
		return () => console.log('teardown 0.2 0 ' + (document.getElementById('m0.2') !== null));
	});
	onMount(() => {
		console.log('run 0.2 1');
		return () => console.log('teardown 0.2 1 ' + (document.getElementById('m0.2') !== null));
	});
</script>

<i id="m0.2"></i>
<C12 />
{#if st.s3 === 0}<C13 />{/if}
