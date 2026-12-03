<script>
	import { getAllContexts, onDestroy, setContext } from 'svelte';
	setContext('a', 4);
	console.log('keys 0.1.0.1.0 1 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.1.0.1.0 2 ' + (document.getElementById('m0.1.0.1.0') !== null)));
</script>

<i id="m0.1.0.1.0"></i>
