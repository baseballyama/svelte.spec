<script>
	import { getAllContexts, getContext, onDestroy, setContext } from 'svelte';
	console.log('got 0.0.1 0 ' + String(getContext('b')));
	setContext('c', 2);
	console.log('keys 0.0.1 2 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.0.1 3 ' + (document.getElementById('m0.0.1') !== null)));
</script>

<i id="m0.0.1"></i>
