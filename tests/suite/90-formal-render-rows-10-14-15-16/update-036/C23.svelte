<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C24 from './C24.svelte';
	import C25 from './C25.svelte';
	import C26 from './C26.svelte';
	onMount(() => {
		console.log('run 2.0.0 0');
		return () => console.log('teardown 2.0.0 0 ' + (document.getElementById('m2.0.0') !== null));
	});
	console.log('init 2.0.0 1');
	setContext('c', 4);
	$effect.pre(() => {
		console.log('init 2.0.0 3');
	});
	console.log('init 2.0.0 4');
</script>

{#snippet sn8_0()}<C24 />{/snippet}
{#snippet sn8_1()}<C25 />{/snippet}
<i id="m2.0.0"></i>
{@render (st.s8 == null ? null : [sn8_0, sn8_1][st.s8])?.()}
<C26 />
