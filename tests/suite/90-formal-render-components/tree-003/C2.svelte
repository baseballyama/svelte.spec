<script>
	import { hasContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	setContext('c', 1);
	console.log('had 0.0.0 1 ' + hasContext('a'));
</script>

{#snippet sn1_0()}<C3 />{/snippet}
{#snippet sn1_1()}<C4 />{/snippet}
{#snippet sn1_2()}<C5 />{/snippet}
<i id="m0.0.0"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1, sn1_2][st.s1])?.()}
