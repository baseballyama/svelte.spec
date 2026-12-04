<script>
	import { getAllContexts, onDestroy, setContext } from 'svelte';
	console.log('keys 0.0.0.0.0 0 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 6);
	onDestroy(() => console.log('teardown 0.0.0.0.0 2 ' + (document.getElementById('m0.0.0.0.0') !== null)));
</script>

<i id="m0.0.0.0.0"></i>
