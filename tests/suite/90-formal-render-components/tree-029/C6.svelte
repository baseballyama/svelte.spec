<script>
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C12 from './C12.svelte';
	import C14 from './C14.svelte';
	const alts6 = [C12, C14];
	let D6 = $derived(st.s6 == null ? null : alts6[st.s6]);
</script>

<i id="m1.1"></i>
{#if st.s3 === 0}<C7 />{/if}
<D6 />
