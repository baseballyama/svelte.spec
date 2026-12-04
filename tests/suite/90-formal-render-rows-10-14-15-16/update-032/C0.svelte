<script>
	import { hasContext, onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C9 from './C9.svelte';
	import C12 from './C12.svelte';
	import C16 from './C16.svelte';
	onMount(() => {
		console.log('run r 0');
	});
	$effect.pre(() => {
		console.log('init r 1');
	});
	onDestroy(() => console.log('teardown r 2 ' + (document.getElementById('mr') !== null)));
	onMount(() => {
		console.log('run r 3');
	});
	console.log('had r 4 ' + hasContext('a'));
</script>

{#snippet sn2_0()}<C9 />{/snippet}
{#snippet sn2_1()}<C12 />{/snippet}
<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
{@render (st.s2 == null ? null : [sn2_0, sn2_1][st.s2])?.()}
{#if st.s5 === 0}<C16 />{/if}
