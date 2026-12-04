<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	import C23 from './C23.svelte';
	setContext('b', 1);
	onMount(() => {
		console.log('run 0.2 1');
		return () => console.log('teardown 0.2 1 ' + (document.getElementById('m0.2') !== null));
	});
</script>

{#snippet sn6_0()}<C21 />{/snippet}
{#snippet sn6_1()}<C22 />{/snippet}
{#snippet sn6_2()}<C23 />{/snippet}
<i id="m0.2"></i>
{@render (st.s6 == null ? null : [sn6_0, sn6_1, sn6_2][st.s6])?.()}
