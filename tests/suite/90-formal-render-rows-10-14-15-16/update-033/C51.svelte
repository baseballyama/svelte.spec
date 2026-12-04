<script>
	import { getAllContexts, getContext, onDestroy, setContext } from 'svelte';
	console.log('keys 2.0.0.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 2.0.0.0 1 ' + String(getContext('a')));
	setContext('c', 4);
	onDestroy(() => console.log('teardown 2.0.0.0 3 ' + (document.getElementById('m2.0.0.0') !== null)));
</script>

<i id="m2.0.0.0"></i>
