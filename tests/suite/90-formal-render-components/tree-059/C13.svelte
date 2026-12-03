<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	setContext('b', 5);
	setContext('b', 6);
	const alts2 = [C14, C15, C16];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
	const alts3 = [C17, C18, C19];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="m1.0"></i>
<D2 />
<D3 />
