<script>
	import { hasContext, setContext } from 'svelte';
	console.log('had 0.1.0.0.0.0 0 ' + hasContext('c'));
	$effect.pre(() => {
		console.log('init 0.1.0.0.0.0 1');
	});
	setContext('c', 5);
</script>

<i id="m0.1.0.0.0.0"></i>
