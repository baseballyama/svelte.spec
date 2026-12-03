<script>
	import { getAllContexts, getContext, onDestroy, setContext } from 'svelte';
	console.log('init 2.0.0.1.1.2 0');
	console.log('got 2.0.0.1.1.2 1 ' + String(getContext('b')));
	console.log('keys 2.0.0.1.1.2 2 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 2.0.0.1.1.2 3 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 7);
	onDestroy(() => console.log('teardown 2.0.0.1.1.2 5 ' + (document.getElementById('m2.0.0.1.1.2') !== null)));
</script>

<i id="m2.0.0.1.1.2"></i>
