<script>
	import { hasContext, onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.2 0');
		return () => console.log('teardown 0.2 0 ' + (document.getElementById('m0.2') !== null));
	});
	console.log('had 0.2 1 ' + hasContext('a'));
	onDestroy(() => console.log('teardown 0.2 2 ' + (document.getElementById('m0.2') !== null)));
	console.log('had 0.2 3 ' + hasContext('a'));
	onMount(() => {
		console.log('run 0.2 4');
		return () => console.log('teardown 0.2 4 ' + (document.getElementById('m0.2') !== null));
	});
</script>

<i id="m0.2"></i>
