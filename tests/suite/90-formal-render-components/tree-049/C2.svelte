<script>
	import { hasContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.0 0');
	});
	console.log('had 0.0 1 ' + hasContext('a'));
</script>

<i id="m0.0"></i>
