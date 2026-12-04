<script>
	import { getAllContexts, onDestroy, setContext } from 'svelte';
	console.log('keys 1.1.0.0.2 0 ' + [...getAllContexts().keys()].join(','));
	console.log('init 1.1.0.0.2 1');
	setContext('a', 3);
	onDestroy(() => console.log('teardown 1.1.0.0.2 3 ' + (document.getElementById('m1.1.0.0.2') !== null)));
</script>

<i id="m1.1.0.0.2"></i>
