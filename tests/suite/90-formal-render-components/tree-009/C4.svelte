<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 1.0.0.0.0 0 ' + String(getContext('a')));
	$effect.pre(() => {
		console.log('init 1.0.0.0.0 1');
	});
	onMount(() => {
		console.log('run 1.0.0.0.0 2');
	});
</script>

<i id="m1.0.0.0.0"></i>
