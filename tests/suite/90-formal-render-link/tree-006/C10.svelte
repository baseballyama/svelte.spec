<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	import C13 from './C13.svelte';
	$effect(() => {
		console.log('run 0.2 0');
	});
	$effect(() => {
		console.log('run 0.2 1');
		return () => console.log('teardown 0.2 1 ' + (document.getElementById('m0.2') !== null));
	});
	console.log('got 0.2 2 ' + String(getContext('b')));
</script>

<i id="m0.2"></i>
{#if st.s5 === 0}<C11 />{/if}
<C13 />
