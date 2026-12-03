<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	onDestroy(() => console.log('teardown 0.0.0.0 0 ' + (document.getElementById('m0.0.0.0') !== null)));
	onDestroy(() => console.log('teardown 0.0.0.0 1 ' + (document.getElementById('m0.0.0.0') !== null)));
</script>

<i id="m0.0.0.0"></i>
{#if st.s2 === 0}<C3 />{/if}
{#if st.s3 === 0}<C4 />{/if}
