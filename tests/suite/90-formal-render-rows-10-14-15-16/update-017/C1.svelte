<script>
	import { getContext, onMount } from 'svelte';
	$effect(() => {
		console.log('run 0 0');
	});
	console.log('got 0 1 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 0 2');
	});
</script>

<i id="m0"></i>
