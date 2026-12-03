<script>
	import { hasContext, onDestroy } from 'svelte';
	console.log('had 0.0.0.0.0.1 0 ' + hasContext('c'));
	$effect.pre(() => {
		console.log('init 0.0.0.0.0.1 1');
	});
	console.log('init 0.0.0.0.0.1 2');
	onDestroy(() => console.log('teardown 0.0.0.0.0.1 3 ' + (document.getElementById('m0.0.0.0.0.1') !== null)));
</script>

<i id="m0.0.0.0.0.1"></i>
