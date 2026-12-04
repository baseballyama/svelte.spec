<script>
	import { st } from './state.svelte.js';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	const alts6 = [C14, C15, C16];
	let D6 = $derived(st.s6 == null ? null : alts6[st.s6]);
</script>

<i id="m2.0"></i>
<D6 />
