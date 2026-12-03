<script>
	import { hasContext } from 'svelte';
	console.log('had 1.0.0.1.1.0 0 ' + hasContext('c'));
	$effect.pre(() => {
		console.log('init 1.0.0.1.1.0 1');
	});
</script>

<i id="m1.0.0.1.1.0"></i>
