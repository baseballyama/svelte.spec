<script>
	import { getAllContexts, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C19 from './C19.svelte';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	console.log('keys 1.0.0.1 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.0.0.1 1');
		return () => console.log('teardown 1.0.0.1 1 ' + (document.getElementById('m1.0.0.1') !== null));
	});
</script>

{#snippet sn8_0()}<C19 />{/snippet}
{#snippet sn8_1()}<C20 />{/snippet}
{#snippet sn8_2()}<C21 />{/snippet}
<i id="m1.0.0.1"></i>
{@render (st.s8 == null ? null : [sn8_0, sn8_1, sn8_2][st.s8])?.()}
