<script>
	import { getAllContexts, onDestroy, setContext } from 'svelte';
	setContext('a', 4);
	console.log('keys 0.0.0.0.1.0 1 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 2);
	onDestroy(() => console.log('teardown 0.0.0.0.1.0 3 ' + (document.getElementById('m0.0.0.0.1.0') !== null)));
</script>

<i id="m0.0.0.0.1.0"></i>
