<script>
	import { st } from './state.svelte.js';
	let { sn0_0, sn0_1, sn0_2 } = $props();
	console.log('init 0 0');
	$effect(() => {
		console.log('run 0 1');
		return () => console.log('teardown 0 1 ' + (document.getElementById('m0') !== null));
	});
</script>

<i id="m0"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1, sn0_2][st.s0])?.()}
