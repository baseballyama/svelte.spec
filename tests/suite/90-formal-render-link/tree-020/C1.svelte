<script>
	import { getAllContexts, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	let { sn0_0, sn0_1 } = $props();
	$effect(() => {
		console.log('run 0 0');
		return () => console.log('teardown 0 0 ' + (document.getElementById('m0') !== null));
	});
	onMount(() => {
		console.log('run 0 1');
		return () => console.log('teardown 0 1 ' + (document.getElementById('m0') !== null));
	});
	console.log('keys 0 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
<C5 />
