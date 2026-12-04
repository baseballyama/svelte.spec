<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	setContext('c', 1);
	onMount(() => {
		console.log('run 0.0.1 1');
	});
	onMount(() => {
		console.log('run 0.0.1 2');
	});
	$effect.pre(() => {
		console.log('init 0.0.1 3');
	});
</script>

{#snippet sn3_0()}<C9 />{/snippet}
{#snippet sn3_1()}<C10 />{/snippet}
{#snippet sn3_2()}<C11 />{/snippet}
<i id="m0.0.1"></i>
{@render (st.s3 == null ? null : [sn3_0, sn3_1, sn3_2][st.s3])?.()}
