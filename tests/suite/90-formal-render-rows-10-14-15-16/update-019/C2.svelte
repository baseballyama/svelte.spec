<script>
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	const alts0 = [C3, C8, C9];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
	const alts2 = [C10, C11];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m1"></i>
<D0 />
<D2 />
