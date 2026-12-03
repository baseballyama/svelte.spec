<script>
	import { st } from './state.svelte.js';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	const alts2 = [C8, C9];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m0.1.0"></i>
<D2 />
