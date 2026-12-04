<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	console.log('init 1.0.0.1 0');
	console.log('had 1.0.0.1 1 ' + hasContext('b'));
	setContext('a', 7);
	onDestroy(() => console.log('teardown 1.0.0.1 3 ' + (document.getElementById('m1.0.0.1') !== null)));
</script>

{#snippet sn6_0()}<C17 />{/snippet}
{#snippet sn6_1()}<C18 />{/snippet}
{#snippet sn6_2()}<C19 />{/snippet}
<i id="m1.0.0.1"></i>
{@render (st.s6 == null ? null : [sn6_0, sn6_1, sn6_2][st.s6])?.()}
