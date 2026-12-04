<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	console.log('had 0.0.0.0 0 ' + hasContext('a'));
	onDestroy(() => console.log('teardown 0.0.0.0 1 ' + (document.getElementById('m0.0.0.0') !== null)));
	setContext('c', 7);
	$effect(() => {
		console.log('run 0.0.0.0 3');
		return () => console.log('teardown 0.0.0.0 3 ' + (document.getElementById('m0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0"></i>
