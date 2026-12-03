<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C27 from './C27.svelte';
	import C28 from './C28.svelte';
	import C29 from './C29.svelte';
	import C30 from './C30.svelte';
	$effect.pre(() => {
		console.log('init 2.0.2 0');
	});
	onMount(() => {
		console.log('run 2.0.2 1');
	});
</script>

{#snippet sn9_0()}<C28 />{/snippet}
{#snippet sn9_1()}<C29 />{/snippet}
{#snippet sn9_2()}<C30 />{/snippet}
<i id="m2.0.2"></i>
<C27 />
{@render (st.s9 == null ? null : [sn9_0, sn9_1, sn9_2][st.s9])?.()}
