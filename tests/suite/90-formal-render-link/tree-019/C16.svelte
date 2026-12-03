<script>
	import { getAllContexts, getContext, hasContext, onDestroy } from 'svelte';
	console.log('got 1.2.0.1.0.1 0 ' + String(getContext('a')));
	console.log('keys 1.2.0.1.0.1 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 1.2.0.1.0.1 2 ' + String(getContext('c')));
	console.log('had 1.2.0.1.0.1 3 ' + hasContext('c'));
	onDestroy(() => console.log('teardown 1.2.0.1.0.1 4 ' + (document.getElementById('m1.2.0.1.0.1') !== null)));
</script>

<i id="m1.2.0.1.0.1"></i>
