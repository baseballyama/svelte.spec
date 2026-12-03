<script>
	import { getAllContexts, hasContext, onDestroy, setContext } from 'svelte';
	console.log('had 1.1.0.0.0.1 0 ' + hasContext('b'));
	console.log('keys 1.1.0.0.0.1 1 ' + [...getAllContexts().keys()].join(','));
	setContext('c', 2);
	onDestroy(() => console.log('teardown 1.1.0.0.0.1 3 ' + (document.getElementById('m1.1.0.0.0.1') !== null)));
</script>

<i id="m1.1.0.0.0.1"></i>
