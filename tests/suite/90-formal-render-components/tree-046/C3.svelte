<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	let { sn1_0, sn1_1, sn1_2 } = $props();
	console.log('got 1.0 0 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 1.0 1');
	});
</script>

<i id="m1.0"></i>
<C4 />
{@render (st.s1 == null ? null : [sn1_0, sn1_1, sn1_2][st.s1])?.()}
