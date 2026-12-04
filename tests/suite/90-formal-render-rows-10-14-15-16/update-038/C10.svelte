<script>
	import { getAllContexts, getContext, hasContext, onDestroy, setContext } from 'svelte';
	setContext('c', 5);
	console.log('had 0.1.0.2.0.1 1 ' + hasContext('c'));
	setContext('a', 9);
	console.log('got 0.1.0.2.0.1 3 ' + String(getContext('a')));
	console.log('keys 0.1.0.2.0.1 4 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.1.0.2.0.1 5 ' + (document.getElementById('m0.1.0.2.0.1') !== null)));
</script>

<i id="m0.1.0.2.0.1"></i>
