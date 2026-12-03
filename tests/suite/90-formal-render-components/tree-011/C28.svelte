<script>
	import { getAllContexts, getContext, hasContext, onDestroy, onMount } from 'svelte';
	import C29 from './C29.svelte';
	console.log('had 2.1 0 ' + hasContext('a'));
	onDestroy(() => console.log('teardown 2.1 1 ' + (document.getElementById('m2.1') !== null)));
	onMount(() => {
		console.log('run 2.1 2');
	});
	console.log('got 2.1 3 ' + String(getContext('a')));
	console.log('keys 2.1 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m2.1"></i>
<C29 />
