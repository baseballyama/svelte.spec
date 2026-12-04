<script>
	import { st } from './state.svelte.js';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	$effect.pre(() => {
		console.log('init 1.1.0 0');
	});
	$effect(() => {
		console.log('run 1.1.0 1');
		return () => console.log('teardown 1.1.0 1 ' + (document.getElementById('m1.1.0') !== null));
	});
</script>

{#snippet sn6_0()}<C15 />{/snippet}
{#snippet sn6_1()}<C16 />{/snippet}
{#snippet sn6_2()}<C17 />{/snippet}
<i id="m1.1.0"></i>
{@render (st.s6 == null ? null : [sn6_0, sn6_1, sn6_2][st.s6])?.()}
<C18 />
