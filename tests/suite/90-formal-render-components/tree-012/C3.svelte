<script>
	import { getAllContexts, getContext, onDestroy } from 'svelte';
	console.log('keys 0.0.0.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.0.0.0 1 ' + String(getContext('a')));
	console.log('got 0.0.0.0 2 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 0.0.0.0 3 ' + (document.getElementById('m0.0.0.0') !== null)));
</script>

<i id="m0.0.0.0"></i>
