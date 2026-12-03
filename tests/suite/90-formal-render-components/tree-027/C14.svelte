<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 1.1.0.0.0.1 0 ' + String(getContext('c')));
	console.log('got 1.1.0.0.0.1 1 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 1.1.0.0.0.1 2');
	});
</script>

<i id="m1.1.0.0.0.1"></i>
