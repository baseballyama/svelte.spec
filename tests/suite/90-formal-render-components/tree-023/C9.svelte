<script>
	import { getAllContexts, onDestroy, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 0.0.1.0.1 0 ' + (document.getElementById('m0.0.1.0.1') !== null)));
	onDestroy(() => console.log('teardown 0.0.1.0.1 1 ' + (document.getElementById('m0.0.1.0.1') !== null)));
	$effect.pre(() => {
		console.log('init 0.0.1.0.1 2');
	});
	console.log('keys 0.0.1.0.1 3 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 6);
</script>

<i id="m0.0.1.0.1"></i>
