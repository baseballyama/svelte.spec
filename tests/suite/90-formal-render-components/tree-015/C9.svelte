<script>
	import { hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	console.log('had 2.1.1 0 ' + hasContext('c'));
	const alts2 = [C10, C11, C12];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

<i id="m2.1.1"></i>
<D2 />
{#if st.s3 === 0}<C13 />{/if}
