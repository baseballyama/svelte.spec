<script>
	import { getAllContexts, hasContext } from 'svelte';
	console.log('had 0 0 ' + hasContext('b'));
	console.log('keys 0 1 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0 2');
		return () => console.log('teardown 0 2 ' + (document.getElementById('m0') !== null));
	});
</script>

<i id="m0"></i>
