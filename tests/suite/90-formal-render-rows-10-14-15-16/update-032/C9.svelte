<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	onDestroy(() => console.log('teardown 1.0 0 ' + (document.getElementById('m1.0') !== null)));
</script>

<i id="m1.0"></i>
{#if st.s3 === 0}<C10 />{/if}
