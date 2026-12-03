<script>
	import { hasContext, onMount } from 'svelte';
	console.log('had 0.1.0.2.1.0 0 ' + hasContext('a'));
	onMount(() => {
		console.log('run 0.1.0.2.1.0 1');
	});
	onMount(() => {
		console.log('run 0.1.0.2.1.0 2');
		return () => console.log('teardown 0.1.0.2.1.0 2 ' + (document.getElementById('m0.1.0.2.1.0') !== null));
	});
</script>

<i id="m0.1.0.2.1.0"></i>
