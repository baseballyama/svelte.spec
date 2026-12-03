<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	import C13 from './C13.svelte';
	onDestroy(() => console.log('teardown 1.1 0 ' + (document.getElementById('m1.1') !== null)));
</script>

<i id="m1.1"></i>
{#if st.s3 === 0}<C9 />{/if}
<C13 />
