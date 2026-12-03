<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	$effect.pre(() => {
		console.log('init 1.0.0.0 0');
	});
	setContext('b', 2);
	setContext('c', 3);
	console.log('had 1.0.0.0 3 ' + hasContext('b'));
	onDestroy(() => console.log('teardown 1.0.0.0 4 ' + (document.getElementById('m1.0.0.0') !== null)));
</script>

<i id="m1.0.0.0"></i>
{#if st.s3 === 0}<C5 />{/if}
