<script>
	import { st } from './state.svelte.js';
	import C43 from './C43.svelte';
	let { sn14_0, sn14_1, sn14_2 } = $props();
	$effect.pre(() => {
		console.log('init 1.1.1 0');
	});
</script>

<i id="m1.1.1"></i>
<C43 />
{@render (st.s14 == null ? null : [sn14_0, sn14_1, sn14_2][st.s14])?.()}
