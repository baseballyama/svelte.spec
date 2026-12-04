<script>
	import { hasContext } from 'svelte';
	console.log('had 1.1.1.1.0.1 0 ' + hasContext('a'));
	$effect(() => {
		console.log('run 1.1.1.1.0.1 1');
		return () => console.log('teardown 1.1.1.1.0.1 1 ' + (document.getElementById('m1.1.1.1.0.1') !== null));
	});
</script>

<i id="m1.1.1.1.0.1"></i>
