<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C21 from './C21.svelte';
	import C23 from './C23.svelte';
	import C26 from './C26.svelte';
	setContext('a', 5);
	console.log('got 2 1 ' + String(getContext('b')));
	console.log('init 2 2');
	console.log('keys 2 3 ' + [...getAllContexts().keys()].join(','));
</script>

{#snippet sn7_0()}<C21 />{/snippet}
{#snippet sn7_1()}<C23 />{/snippet}
{#snippet sn7_2()}<C26 />{/snippet}
<i id="m2"></i>
{@render (st.s7 == null ? null : [sn7_0, sn7_1, sn7_2][st.s7])?.()}
