<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	onDestroy(() => console.log('teardown 0.0.0 0 ' + (document.getElementById('m0.0.0') !== null)));
	console.log('had 0.0.0 1 ' + hasContext('a'));
	$effect.pre(() => {
		console.log('init 0.0.0 2');
	});
	setContext('b', 4);
	$effect.pre(() => {
		console.log('init 0.0.0 4');
	});
	onDestroy(() => console.log('teardown 0.0.0 5 ' + (document.getElementById('m0.0.0') !== null)));
</script>

<i id="m0.0.0"></i>
<C3 />
{#if st.s1 === 0}<C4 />{/if}
