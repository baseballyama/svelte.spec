<script>
	import { getAllContexts, getContext, onDestroy, onMount } from 'svelte';
	onDestroy(() => console.log('teardown 2.0.1.1.2 0 ' + (document.getElementById('m2.0.1.1.2') !== null)));
	onMount(() => {
		console.log('run 2.0.1.1.2 1');
	});
	console.log('got 2.0.1.1.2 2 ' + String(getContext('a')));
	console.log('keys 2.0.1.1.2 3 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 2.0.1.1.2 4');
	});
	onDestroy(() => console.log('teardown 2.0.1.1.2 5 ' + (document.getElementById('m2.0.1.1.2') !== null)));
</script>

<i id="m2.0.1.1.2"></i>
