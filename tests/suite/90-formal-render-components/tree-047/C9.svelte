<script>
	import { hasContext, onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	let { sn3_0, sn3_1 } = $props();
	onDestroy(() => console.log('teardown 0.1.1 0 ' + (document.getElementById('m0.1.1') !== null)));
	$effect(() => {
		console.log('run 0.1.1 1');
	});
	setContext('b', 1);
	console.log('had 0.1.1 3 ' + hasContext('b'));
	onMount(() => {
		console.log('run 0.1.1 4');
		return () => console.log('teardown 0.1.1 4 ' + (document.getElementById('m0.1.1') !== null));
	});
</script>

<i id="m0.1.1"></i>
{@render (st.s3 == null ? null : [sn3_0, sn3_1][st.s3])?.()}
