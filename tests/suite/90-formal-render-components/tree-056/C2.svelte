<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	$effect.pre(() => {
		console.log('init 0.0.0 0');
	});
	console.log('got 0.0.0 1 ' + String(getContext('b')));
	setContext('c', 2);
	console.log('had 0.0.0 3 ' + hasContext('a'));
</script>

{#snippet sn1_0()}<C4 />{/snippet}
{#snippet sn1_1()}<C5 />{/snippet}
<i id="m0.0.0"></i>
<C3 />
{@render (st.s1 == null ? null : [sn1_0, sn1_1][st.s1])?.()}
