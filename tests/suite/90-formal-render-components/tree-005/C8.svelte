<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	import C11 from './C11.svelte';
	setContext('a', 1);
	setContext('c', 4);
	console.log('init 1.1 2');
</script>

{#snippet sn3_0()}<C9 />{/snippet}
{#snippet sn3_1()}<C11 />{/snippet}
<i id="m1.1"></i>
{@render (st.s3 == null ? null : [sn3_0, sn3_1][st.s3])?.()}
