<script>
	import { st } from './state.svelte.js';
	let { sn0_0, sn0_1, sn0_2 } = $props();
	$effect(() => {
		console.log('run 1.0 0');
	});
</script>

<i id="m1.0"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1, sn0_2][st.s0])?.()}
