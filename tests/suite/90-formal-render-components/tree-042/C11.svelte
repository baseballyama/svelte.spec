<script>
	import { hasContext } from 'svelte';
	console.log('had 0.1.0.0.0.0 0 ' + hasContext('b'));
	$effect(() => {
		console.log('run 0.1.0.0.0.0 1');
		return () => console.log('teardown 0.1.0.0.0.0 1 ' + (document.getElementById('m0.1.0.0.0.0') !== null));
	});
</script>

<i id="m0.1.0.0.0.0"></i>
