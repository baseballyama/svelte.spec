<script>
	import { getAllContexts, getContext, hasContext, onDestroy } from 'svelte';
	console.log('got 0.1.1.0.0 0 ' + String(getContext('a')));
	console.log('had 0.1.1.0.0 1 ' + hasContext('b'));
	onDestroy(() => console.log('teardown 0.1.1.0.0 2 ' + (document.getElementById('m0.1.1.0.0') !== null)));
	onDestroy(() => console.log('teardown 0.1.1.0.0 3 ' + (document.getElementById('m0.1.1.0.0') !== null)));
	console.log('keys 0.1.1.0.0 4 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.1.1.0.0 5 ' + (document.getElementById('m0.1.1.0.0') !== null)));
</script>

<i id="m0.1.1.0.0"></i>
