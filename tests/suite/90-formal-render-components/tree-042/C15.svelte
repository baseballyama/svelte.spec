<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	onDestroy(() => console.log('teardown 0.1.0.2 0 ' + (document.getElementById('m0.1.0.2') !== null)));
</script>

{#snippet sn5_0()}<C17 />{/snippet}
{#snippet sn5_1()}<C18 />{/snippet}
{#snippet sn5_2()}<C19 />{/snippet}
<i id="m0.1.0.2"></i>
<C16 />
{@render (st.s5 == null ? null : [sn5_0, sn5_1, sn5_2][st.s5])?.()}
