<script>
	import { hasContext } from 'svelte';
	console.log('had 0.0.1.1 0 ' + hasContext('c'));
	$effect.pre(() => {
		console.log('init 0.0.1.1 1');
	});
	$effect.pre(() => {
		console.log('init 0.0.1.1 2');
	});
</script>

<i id="m0.0.1.1"></i>
