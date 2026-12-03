<script>
	import { getContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.0.0.1 0');
	});
	console.log('got 0.0.0.1 1 ' + String(getContext('c')));
</script>

<i id="m0.0.0.1"></i>
