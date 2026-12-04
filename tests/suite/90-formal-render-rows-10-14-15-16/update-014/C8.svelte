<script>
	import { getContext, hasContext, onMount } from 'svelte';
	console.log('got 0.0.1.1.1 0 ' + String(getContext('c')));
	console.log('had 0.0.1.1.1 1 ' + hasContext('c'));
	onMount(() => {
		console.log('run 0.0.1.1.1 2');
	});
</script>

<i id="m0.0.1.1.1"></i>
