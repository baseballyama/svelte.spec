<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	onDestroy(() => console.log('teardown 0.0.2 0 ' + (document.getElementById('m0.0.2') !== null)));
</script>

<i id="m0.0.2"></i>
<C7 />
{#if st.s1 === 0}<C8 />{/if}
