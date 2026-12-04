<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	onMount(() => {
		console.log('run 0.0.1.1 0');
	});
	onMount(() => {
		console.log('run 0.0.1.1 1');
		return () => console.log('teardown 0.0.1.1 1 ' + (document.getElementById('m0.0.1.1') !== null));
	});
</script>

<i id="m0.0.1.1"></i>
<C9 />
{#if st.s3 === 0}<C10 />{/if}
