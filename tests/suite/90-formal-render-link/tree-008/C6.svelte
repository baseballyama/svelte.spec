<script>
	import { getContext, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.0.1.1 0');
	});
	onMount(() => {
		console.log('run 0.0.1.1 1');
	});
	console.log('got 0.0.1.1 2 ' + String(getContext('b')));
</script>

<i id="m0.0.1.1"></i>
