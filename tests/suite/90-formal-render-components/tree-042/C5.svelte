<script>
	import { getAllContexts, getContext, onDestroy, setContext } from 'svelte';
	console.log('got 0.0.0.0.0.2 0 ' + String(getContext('a')));
	console.log('keys 0.0.0.0.0.2 1 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 8);
	onDestroy(() => console.log('teardown 0.0.0.0.0.2 3 ' + (document.getElementById('m0.0.0.0.0.2') !== null)));
</script>

<i id="m0.0.0.0.0.2"></i>
