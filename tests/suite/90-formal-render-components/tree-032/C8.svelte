<script>
	import { onMount } from 'svelte';
	console.log('init 0.0.1.1.0.1 0');
	$effect.pre(() => {
		console.log('init 0.0.1.1.0.1 1');
	});
	onMount(() => {
		console.log('run 0.0.1.1.0.1 2');
		return () => console.log('teardown 0.0.1.1.0.1 2 ' + (document.getElementById('m0.0.1.1.0.1') !== null));
	});
</script>

<i id="m0.0.1.1.0.1"></i>
