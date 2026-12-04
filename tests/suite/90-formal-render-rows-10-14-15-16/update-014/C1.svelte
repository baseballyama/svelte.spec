<script>
	import { getAllContexts, hasContext, onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C9 from './C9.svelte';
	console.log('had 0.0 0 ' + hasContext('b'));
	setContext('b', 6);
	onMount(() => {
		console.log('run 0.0 2');
	});
	console.log('keys 0.0 3 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.0 4 ' + (document.getElementById('m0.0') !== null)));
	onDestroy(() => console.log('teardown 0.0 5 ' + (document.getElementById('m0.0') !== null)));
	const alts2 = [C5, C6, C9];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

{#snippet sn1_0()}<C2 />{/snippet}
{#snippet sn1_1()}<C4 />{/snippet}
<i id="m0.0"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1][st.s1])?.()}
<D2 />
