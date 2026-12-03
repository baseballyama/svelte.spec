<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	$effect.pre(() => {
		console.log('init 0.1.1 0');
	});
	onMount(() => {
		console.log('run 0.1.1 1');
		return () => console.log('teardown 0.1.1 1 ' + (document.getElementById('m0.1.1') !== null));
	});
	console.log('keys 0.1.1 2 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 9);
	onMount(() => {
		console.log('run 0.1.1 4');
		return () => console.log('teardown 0.1.1 4 ' + (document.getElementById('m0.1.1') !== null));
	});
</script>

{#snippet sn4_0()}<C12 />{/snippet}
{#snippet sn4_1()}<C13 />{/snippet}
<i id="m0.1.1"></i>
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
<C14 />
