<script>
	import { getAllContexts, getContext, hasContext, onMount } from 'svelte';
	console.log('keys 1.2.1.0.1.2 0 ' + [...getAllContexts().keys()].join(','));
	console.log('init 1.2.1.0.1.2 1');
	onMount(() => {
		console.log('run 1.2.1.0.1.2 2');
		return () => console.log('teardown 1.2.1.0.1.2 2 ' + (document.getElementById('m1.2.1.0.1.2') !== null));
	});
	console.log('got 1.2.1.0.1.2 3 ' + String(getContext('c')));
	console.log('had 1.2.1.0.1.2 4 ' + hasContext('a'));
	$effect(() => {
		console.log('run 1.2.1.0.1.2 5');
		return () => console.log('teardown 1.2.1.0.1.2 5 ' + (document.getElementById('m1.2.1.0.1.2') !== null));
	});
</script>

<i id="m1.2.1.0.1.2"></i>
