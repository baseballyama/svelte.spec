<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	onDestroy(() => console.log('teardown 1.1.1 0 ' + (document.getElementById('m1.1.1') !== null)));
</script>

{#snippet sn3_0()}<C12 />{/snippet}
{#snippet sn3_1()}<C13 />{/snippet}
<i id="m1.1.1"></i>
{@render (st.s3 == null ? null : [sn3_0, sn3_1][st.s3])?.()}
<C14 />
