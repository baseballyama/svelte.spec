<script>
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	const alts4 = [C10, C11, C12];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m0.0.1"></i>
<D4 />
