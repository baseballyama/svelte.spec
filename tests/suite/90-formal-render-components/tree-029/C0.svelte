<script>
	import { getContext, hasContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C19 from './C19.svelte';
	console.log('got r 0 ' + String(getContext('a')));
	onMount(() => {
		console.log('run r 1');
		return () => console.log('teardown r 1 ' + (document.getElementById('mr') !== null));
	});
	setContext('a', 5);
	console.log('had r 3 ' + hasContext('b'));
</script>

{#snippet sn2_0()}<C5 />{/snippet}
{#snippet sn2_1()}<C6 />{/snippet}
{#snippet sn2_2()}<C19 />{/snippet}
<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
{@render (st.s2 == null ? null : [sn2_0, sn2_1, sn2_2][st.s2])?.()}
