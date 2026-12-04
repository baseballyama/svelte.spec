<script>
	import { getContext, hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	console.log('had 0.1.1.0 0 ' + hasContext('a'));
	console.log('got 0.1.1.0 1 ' + String(getContext('b')));
	console.log('init 0.1.1.0 2');
	console.log('had 0.1.1.0 3 ' + hasContext('b'));
	$effect(() => {
		console.log('run 0.1.1.0 4');
		return () => console.log('teardown 0.1.1.0 4 ' + (document.getElementById('m0.1.1.0') !== null));
	});
</script>

<i id="m0.1.1.0"></i>
<C11 />
{#if st.s5 === 0}<C12 />{/if}
