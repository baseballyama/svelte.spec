<script>
	import { hasContext, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 0.1.0.0.1 0 ' + (document.getElementById('m0.1.0.0.1') !== null)));
	$effect(() => {
		console.log('run 0.1.0.0.1 1');
		return () => console.log('teardown 0.1.0.0.1 1 ' + (document.getElementById('m0.1.0.0.1') !== null));
	});
	console.log('had 0.1.0.0.1 2 ' + hasContext('c'));
	onDestroy(() => console.log('teardown 0.1.0.0.1 3 ' + (document.getElementById('m0.1.0.0.1') !== null)));
</script>

<i id="m0.1.0.0.1"></i>
