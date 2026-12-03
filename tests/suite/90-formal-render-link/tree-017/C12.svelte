<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 0.1.1.1.0 0 ' + String(getContext('c')));
	console.log('init 0.1.1.1.0 1');
	onMount(() => {
		console.log('run 0.1.1.1.0 2');
	});
	console.log('got 0.1.1.1.0 3 ' + String(getContext('c')));
</script>

<i id="m0.1.1.1.0"></i>
