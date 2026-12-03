<script>
	import { hasContext, onMount } from 'svelte';
	console.log('had 1.0.0.1.2 0 ' + hasContext('a'));
	$effect.pre(() => {
		console.log('init 1.0.0.1.2 1');
	});
	onMount(() => {
		console.log('run 1.0.0.1.2 2');
	});
</script>

<i id="m1.0.0.1.2"></i>
