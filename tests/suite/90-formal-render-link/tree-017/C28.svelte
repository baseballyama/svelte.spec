<script>
	import { hasContext, onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.2.0.0.0.1 0');
		return () => console.log('teardown 2.2.0.0.0.1 0 ' + (document.getElementById('m2.2.0.0.0.1') !== null));
	});
	onDestroy(() => console.log('teardown 2.2.0.0.0.1 1 ' + (document.getElementById('m2.2.0.0.0.1') !== null)));
	console.log('had 2.2.0.0.0.1 2 ' + hasContext('c'));
	onDestroy(() => console.log('teardown 2.2.0.0.0.1 3 ' + (document.getElementById('m2.2.0.0.0.1') !== null)));
</script>

<i id="m2.2.0.0.0.1"></i>
