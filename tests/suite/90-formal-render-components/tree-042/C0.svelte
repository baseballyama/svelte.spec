<script>
	import { getAllContexts, hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C9 from './C9.svelte';
	import C20 from './C20.svelte';
	import C22 from './C22.svelte';
	$effect(() => {
		console.log('run r 0');
	});
	console.log('keys r 1 ' + [...getAllContexts().keys()].join(','));
	console.log('had r 2 ' + hasContext('b'));
	const alts0 = [C1, C9];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="mr"></i>
<D0 />
{#if st.s6 === 0}<C20 />{/if}
<C22 />
