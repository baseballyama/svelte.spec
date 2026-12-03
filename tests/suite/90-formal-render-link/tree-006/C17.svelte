<script>
	import { onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	setContext('b', 9);
	setContext('b', 8);
	$effect.pre(() => {
		console.log('init 1.1 2');
	});
	console.log('init 1.1 3');
	setContext('a', 9);
	onDestroy(() => console.log('teardown 1.1 5 ' + (document.getElementById('m1.1') !== null)));
</script>

<i id="m1.1"></i>
{#if st.s8 === 0}<C18 />{/if}
<C19 />
