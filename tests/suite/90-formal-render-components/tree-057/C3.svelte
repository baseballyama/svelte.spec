<script>
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	$effect.pre(() => {
		console.log('init 0.1.0.0 0');
	});
	const alts2 = [C4, C5, C6];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m0.1.0.0"></i>
<D2 />
