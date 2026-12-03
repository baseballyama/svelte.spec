<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	console.log('got 1.1.0.0 0 ' + String(getContext('b')));
</script>

{#snippet sn5_0()}<C13 />{/snippet}
{#snippet sn5_1()}<C14 />{/snippet}
{#snippet sn5_2()}<C15 />{/snippet}
<i id="m1.1.0.0"></i>
{@render (st.s5 == null ? null : [sn5_0, sn5_1, sn5_2][st.s5])?.()}
<C16 />
