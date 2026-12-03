<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C6 from './C6.svelte';
	onDestroy(() => console.log('teardown 1.0.0 0 ' + (document.getElementById('m1.0.0') !== null)));
</script>

<i id="m1.0.0"></i>
{#if st.s2 === 0}<C6 />{/if}
