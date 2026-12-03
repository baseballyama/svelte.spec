<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C28 from './C28.svelte';
	import C32 from './C32.svelte';
	import C36 from './C36.svelte';
	console.log('init 2 0');
	onMount(() => {
		console.log('run 2 1');
	});
	console.log('got 2 2 ' + String(getContext('b')));
</script>

{#snippet sn10_0()}<C28 />{/snippet}
{#snippet sn10_1()}<C32 />{/snippet}
<i id="m2"></i>
{@render (st.s10 == null ? null : [sn10_0, sn10_1][st.s10])?.()}
<C36 />
