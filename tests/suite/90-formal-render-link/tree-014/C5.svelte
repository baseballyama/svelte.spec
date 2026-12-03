<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 0.0.1.0 0 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.0.1.0 1');
	});
	$effect.pre(() => {
		console.log('init 0.0.1.0 2');
	});
</script>

<i id="m0.0.1.0"></i>
