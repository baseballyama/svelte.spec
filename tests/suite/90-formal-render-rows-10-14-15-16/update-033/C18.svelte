<script>
	import { hasContext, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.1.0.0.1.1 0');
	});
	console.log('had 0.1.0.0.1.1 1 ' + hasContext('b'));
	onMount(() => {
		console.log('run 0.1.0.0.1.1 2');
	});
</script>

<i id="m0.1.0.0.1.1"></i>
