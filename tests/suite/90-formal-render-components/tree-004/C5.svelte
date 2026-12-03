<script>
	import { getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	let { sn2_0, sn2_1, sn2_2 } = $props();
	console.log('got 0.0.1 0 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 0.0.1 1 ' + (document.getElementById('m0.0.1') !== null)));
</script>

<i id="m0.0.1"></i>
{@render (st.s2 == null ? null : [sn2_0, sn2_1, sn2_2][st.s2])?.()}
<C9 />
