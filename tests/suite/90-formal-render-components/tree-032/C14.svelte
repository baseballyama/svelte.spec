<script>
	import { getAllContexts, getContext, onDestroy, onMount } from 'svelte';
	import C15 from './C15.svelte';
	console.log('got 0.2.1.0 0 ' + String(getContext('b')));
	console.log('init 0.2.1.0 1');
	onMount(() => {
		console.log('run 0.2.1.0 2');
	});
	console.log('keys 0.2.1.0 3 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.2.1.0 4 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 0.2.1.0 5 ' + (document.getElementById('m0.2.1.0') !== null)));
</script>

<i id="m0.2.1.0"></i>
<C15 />
