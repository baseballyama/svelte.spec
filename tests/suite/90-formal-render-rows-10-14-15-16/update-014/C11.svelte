<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	setContext('a', 8);
	setContext('b', 2);
	onMount(() => {
		console.log('run 0.1.0.0 2');
	});
	onMount(() => {
		console.log('run 0.1.0.0 3');
	});
	console.log('keys 0.1.0.0 4 ' + [...getAllContexts().keys()].join(','));
</script>

{#snippet sn4_0()}<C12 />{/snippet}
{#snippet sn4_1()}<C13 />{/snippet}
{#snippet sn4_2()}<C14 />{/snippet}
<i id="m0.1.0.0"></i>
{@render (st.s4 == null ? null : [sn4_0, sn4_1, sn4_2][st.s4])?.()}
