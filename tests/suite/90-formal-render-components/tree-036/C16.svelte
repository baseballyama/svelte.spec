<script>
	import { st } from './state.svelte.js';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	$effect(() => {
		console.log('run 2.0.1.0 0');
		return () => console.log('teardown 2.0.1.0 0 ' + (document.getElementById('m2.0.1.0') !== null));
	});
</script>

{#snippet sn6_0()}<C18 />{/snippet}
{#snippet sn6_1()}<C19 />{/snippet}
<i id="m2.0.1.0"></i>
<C17 />
{@render (st.s6 == null ? null : [sn6_0, sn6_1][st.s6])?.()}
