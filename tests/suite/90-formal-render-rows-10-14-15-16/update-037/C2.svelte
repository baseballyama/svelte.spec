<script>
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	$effect.pre(() => {
		console.log('init 0.0.0 0');
	});
	const alts1 = [C3, C4, C5];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.0.0"></i>
<D1 />
