<script>
	import { onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C33 from './C33.svelte';
	import C34 from './C34.svelte';
	import C35 from './C35.svelte';
	import C36 from './C36.svelte';
	import C40 from './C40.svelte';
	onDestroy(() => console.log('teardown 2.0 0 ' + (document.getElementById('m2.0') !== null)));
	setContext('c', 4);
	onDestroy(() => console.log('teardown 2.0 2 ' + (document.getElementById('m2.0') !== null)));
</script>

{#snippet sn10_0()}<C36 />{/snippet}
{#snippet sn10_1()}<C40 />{/snippet}
<i id="m2.0"></i>
<C33>{#snippet sn9_0()}<C34 />{/snippet}{#snippet sn9_1()}<C35 />{/snippet}</C33>
{@render (st.s10 == null ? null : [sn10_0, sn10_1][st.s10])?.()}
