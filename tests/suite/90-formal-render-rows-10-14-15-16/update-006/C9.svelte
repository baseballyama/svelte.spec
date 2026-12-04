<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	onDestroy(() => console.log('teardown 0.0.2 0 ' + (document.getElementById('m0.0.2') !== null)));
	onDestroy(() => console.log('teardown 0.0.2 1 ' + (document.getElementById('m0.0.2') !== null)));
</script>

<i id="m0.0.2"></i>
{#if st.s3 === 0}<C10 />{/if}
