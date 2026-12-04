<script>
	import { getAllContexts, getContext, onDestroy } from 'svelte';
	console.log('got 0.0 0 ' + String(getContext('c')));
	console.log('keys 0.0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.0 2 ' + String(getContext('c')));
	console.log('keys 0.0 3 ' + [...getAllContexts().keys()].join(','));
	console.log('init 0.0 4');
	onDestroy(() => console.log('teardown 0.0 5 ' + (document.getElementById('m0.0') !== null)));
</script>

<i id="m0.0"></i>
