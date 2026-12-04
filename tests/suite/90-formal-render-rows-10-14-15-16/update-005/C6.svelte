<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C11 from './C11.svelte';
	onMount(() => {
		console.log('run 0.1 0');
		return () => console.log('teardown 0.1 0 ' + (document.getElementById('m0.1') !== null));
	});
</script>

{#snippet sn1_0()}<C7 />{/snippet}
{#snippet sn1_1()}<C11 />{/snippet}
<i id="m0.1"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1][st.s1])?.()}
