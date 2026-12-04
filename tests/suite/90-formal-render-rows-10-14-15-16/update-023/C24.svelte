<script>
	import { getAllContexts, getContext, onDestroy } from 'svelte';
	console.log('got 2.1.0.0.0.1 0 ' + String(getContext('b')));
	console.log('keys 2.1.0.0.0.1 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 2.1.0.0.0.1 2 ' + String(getContext('b')));
	console.log('got 2.1.0.0.0.1 3 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 2.1.0.0.0.1 4 ' + (document.getElementById('m2.1.0.0.0.1') !== null)));
</script>

<i id="m2.1.0.0.0.1"></i>
