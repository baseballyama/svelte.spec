<script>
	import { st } from './state.svelte.js';
	import C27 from './C27.svelte';
	import C28 from './C28.svelte';
	import C29 from './C29.svelte';
	const alts11 = [C27, C28, C29];
	let D11 = $derived(st.s11 == null ? null : alts11[st.s11]);
</script>

<i id="m2.2.0.0"></i>
<D11 />
