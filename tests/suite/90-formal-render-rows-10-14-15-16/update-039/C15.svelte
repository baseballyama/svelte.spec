<script>
	import { getAllContexts } from 'svelte';
	import { st } from './state.svelte.js';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	console.log('keys 1.1.1.0 0 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 1.1.1.0 1');
	});
</script>

{#snippet sn5_0()}<C16 />{/snippet}
{#snippet sn5_1()}<C17 />{/snippet}
<i id="m1.1.1.0"></i>
{@render (st.s5 == null ? null : [sn5_0, sn5_1][st.s5])?.()}
