<script>
	import { getAllContexts, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C10 from './C10.svelte';
	import C16 from './C16.svelte';
	import C20 from './C20.svelte';
	import C32 from './C32.svelte';
	$effect.pre(() => {
		console.log('init r 0');
	});
	setContext('a', 8);
	console.log('keys r 2 ' + [...getAllContexts().keys()].join(','));
	console.log('init r 3');
</script>

{#snippet sn0_0()}<C1 />{/snippet}
{#snippet sn0_1()}<C10 />{/snippet}
{#snippet sn0_2()}<C16 />{/snippet}
<i id="mr"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1, sn0_2][st.s0])?.()}
<C20 />
{#if st.s8 === 0}<C32 />{/if}
