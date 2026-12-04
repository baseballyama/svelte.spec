<script>
	import { getAllContexts, onDestroy, setContext } from 'svelte';
	setContext('a', 6);
	setContext('a', 4);
	$effect.pre(() => {
		console.log('init 0.1.0.0.0.0 2');
	});
	console.log('keys 0.1.0.0.0.0 3 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 0.1.0.0.0.0 4');
	});
	onDestroy(() => console.log('teardown 0.1.0.0.0.0 5 ' + (document.getElementById('m0.1.0.0.0.0') !== null)));
</script>

<i id="m0.1.0.0.0.0"></i>
