<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C13 from './C13.svelte';
	setContext('b', 9);
	$effect.pre(() => {
		console.log('init r 1');
	});
	console.log('init r 2');
	onMount(() => {
		console.log('run r 3');
	});
</script>

{#snippet sn0_0()}<C1 />{/snippet}
{#snippet sn0_1()}<C2 />{/snippet}
<i id="mr"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
{#if st.s5 === 0}<C13 />{/if}
