<script>
	import { hasContext, onMount } from 'svelte';
	console.log('init 2.2.1.1.0 0');
	onMount(() => {
		console.log('run 2.2.1.1.0 1');
		return () => console.log('teardown 2.2.1.1.0 1 ' + (document.getElementById('m2.2.1.1.0') !== null));
	});
	console.log('had 2.2.1.1.0 2 ' + hasContext('a'));
	console.log('had 2.2.1.1.0 3 ' + hasContext('c'));
</script>

<i id="m2.2.1.1.0"></i>
