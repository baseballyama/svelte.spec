<script>
	import { hasContext } from 'svelte';
	$effect(() => {
		console.log('run 0.1.0.0.0.2 0');
	});
	console.log('had 0.1.0.0.0.2 1 ' + hasContext('a'));
</script>

<i id="m0.1.0.0.0.2"></i>
