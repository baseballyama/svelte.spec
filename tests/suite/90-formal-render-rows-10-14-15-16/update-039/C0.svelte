<script>
	import { getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C22 from './C22.svelte';
	setContext('b', 6);
	console.log('init r 1');
	console.log('got r 2 ' + String(getContext('c')));
	setContext('b', 4);
</script>

{#snippet sn3_0()}<C10 />{/snippet}
{#snippet sn3_1()}<C11 />{/snippet}
{#snippet sn3_2()}<C22 />{/snippet}
<i id="mr"></i>
<C1 />
{@render (st.s3 == null ? null : [sn3_0, sn3_1, sn3_2][st.s3])?.()}
