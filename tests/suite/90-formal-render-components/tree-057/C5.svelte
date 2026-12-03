<script>
	import { hasContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.1.0.0.0.1 0');
		return () => console.log('teardown 0.1.0.0.0.1 0 ' + (document.getElementById('m0.1.0.0.0.1') !== null));
	});
	console.log('had 0.1.0.0.0.1 1 ' + hasContext('c'));
</script>

<i id="m0.1.0.0.0.1"></i>
