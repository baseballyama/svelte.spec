<script>
	import { getAllContexts, onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C17 from './C17.svelte';
	import C20 from './C20.svelte';
	import C27 from './C27.svelte';
	import C28 from './C28.svelte';
	import C29 from './C29.svelte';
	console.log('keys 2.0 0 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 2.0 1');
		return () => console.log('teardown 2.0 1 ' + (document.getElementById('m2.0') !== null));
	});
	setContext('c', 5);
	console.log('keys 2.0 3 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 2.0 4');
		return () => console.log('teardown 2.0 4 ' + (document.getElementById('m2.0') !== null));
	});
	onDestroy(() => console.log('teardown 2.0 5 ' + (document.getElementById('m2.0') !== null)));
	const alts8 = [C17, C20, C27];
	let D8 = $derived(st.s8 == null ? null : alts8[st.s8]);
</script>

{#snippet sn11_0()}<C28 />{/snippet}
{#snippet sn11_1()}<C29 />{/snippet}
<i id="m2.0"></i>
<D8 />
{@render (st.s11 == null ? null : [sn11_0, sn11_1][st.s11])?.()}
