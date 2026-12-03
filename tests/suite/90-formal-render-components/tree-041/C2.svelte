<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	console.log('keys 0.0.0.0 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.0.0.0 1');
	});
	setContext('a', 1);
	setContext('a', 5);
	setContext('a', 6);
</script>

{#snippet sn2_0()}<C3 />{/snippet}
{#snippet sn2_1()}<C4 />{/snippet}
<i id="m0.0.0.0"></i>
{@render (st.s2 == null ? null : [sn2_0, sn2_1][st.s2])?.()}
