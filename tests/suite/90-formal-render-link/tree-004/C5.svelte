<script>
	import { onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	setContext('c', 3);
	$effect.pre(() => {
		console.log('init 2.0.0.0 1');
	});
	setContext('a', 7);
	onDestroy(() => console.log('teardown 2.0.0.0 3 ' + (document.getElementById('m2.0.0.0') !== null)));
</script>

<i id="m2.0.0.0"></i>
{#if st.s4 === 0}<C6 />{/if}
{#if st.s5 === 0}<C7 />{/if}
