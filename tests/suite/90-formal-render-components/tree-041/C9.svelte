<script>
	import { getAllContexts, onDestroy, setContext } from 'svelte';
	setContext('b', 9);
	console.log('init 1.0.0 1');
	console.log('keys 1.0.0 2 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 2);
	setContext('b', 4);
	onDestroy(() => console.log('teardown 1.0.0 5 ' + (document.getElementById('m1.0.0') !== null)));
</script>

<i id="m1.0.0"></i>
