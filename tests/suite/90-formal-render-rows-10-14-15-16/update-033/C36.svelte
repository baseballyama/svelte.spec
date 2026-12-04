<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C37 from './C37.svelte';
	let { sn13_0, sn13_1 } = $props();
	console.log('got 1.0.0 0 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1.0.0 1');
		return () => console.log('teardown 1.0.0 1 ' + (document.getElementById('m1.0.0') !== null));
	});
	console.log('keys 1.0.0 2 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.0.0 3');
	});
</script>

<i id="m1.0.0"></i>
<C37 />
{@render (st.s13 == null ? null : [sn13_0, sn13_1][st.s13])?.()}
