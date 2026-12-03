<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	onMount(() => {
		console.log('run r 0');
		return () => console.log('teardown r 0 ' + (document.getElementById('mr') !== null));
	});
	console.log('got r 1 ' + String(getContext('a')));
	console.log('keys r 2 ' + [...getAllContexts().keys()].join(','));
	const alts0 = [C1, C2];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
	const alts1 = [C3, C4, C10];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="mr"></i>
<D0 />
<D1 />
{#if st.s3 === 0}<C11 />{/if}
