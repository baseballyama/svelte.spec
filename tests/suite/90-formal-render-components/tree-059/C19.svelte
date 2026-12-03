<script>
	import { getAllContexts, onDestroy, setContext } from 'svelte';
	console.log('keys 1.0.1.2 0 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 1.0.1.2 1');
	});
	setContext('a', 5);
	$effect.pre(() => {
		console.log('init 1.0.1.2 3');
	});
	setContext('b', 5);
	onDestroy(() => console.log('teardown 1.0.1.2 5 ' + (document.getElementById('m1.0.1.2') !== null)));
</script>

<i id="m1.0.1.2"></i>
