<script>
	import { getContext, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.1 0');
	});
	onMount(() => {
		console.log('run 0.1 1');
	});
	console.log('got 0.1 2 ' + String(getContext('a')));
	console.log('init 0.1 3');
</script>

<i id="m0.1"></i>
