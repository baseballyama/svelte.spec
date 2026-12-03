<script>
	import { getContext, hasContext, onMount } from 'svelte';
	console.log('had 0.1.0.0.1 0 ' + hasContext('b'));
	$effect.pre(() => {
		console.log('init 0.1.0.0.1 1');
	});
	onMount(() => {
		console.log('run 0.1.0.0.1 2');
	});
	console.log('got 0.1.0.0.1 3 ' + String(getContext('a')));
</script>

<i id="m0.1.0.0.1"></i>
