<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C9 from './C9.svelte';
	import C18 from './C18.svelte';
	import C22 from './C22.svelte';
	setContext('a', 9);
	console.log('init r 1');
	console.log('init r 2');
	const alts3 = [C9, C18, C22];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
<D3 />
