<script>
	import { getContext, hasContext, onMount } from 'svelte';
	console.log('got 0.0.1.0 0 ' + String(getContext('c')));
	console.log('had 0.0.1.0 1 ' + hasContext('a'));
	onMount(() => {
		console.log('run 0.0.1.0 2');
	});
	console.log('had 0.0.1.0 3 ' + hasContext('a'));
</script>

<i id="m0.0.1.0"></i>
