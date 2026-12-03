<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	import C6 from './C6.svelte';
	import C10 from './C10.svelte';
	onMount(() => {
		console.log('run 1.0 0');
		return () => console.log('teardown 1.0 0 ' + (document.getElementById('m1.0') !== null));
	});
</script>

{#snippet sn1_0()}<C4 />{/snippet}
{#snippet sn1_1()}<C6 />{/snippet}
<i id="m1.0"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1][st.s1])?.()}
<C10 />
