<script>
	import { hasContext, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.1.0.0.1 0');
	});
	console.log('had 0.1.0.0.1 1 ' + hasContext('b'));
	onMount(() => {
		console.log('run 0.1.0.0.1 2');
		return () => console.log('teardown 0.1.0.0.1 2 ' + (document.getElementById('m0.1.0.0.1') !== null));
	});
	onMount(() => {
		console.log('run 0.1.0.0.1 3');
	});
	onMount(() => {
		console.log('run 0.1.0.0.1 4');
		return () => console.log('teardown 0.1.0.0.1 4 ' + (document.getElementById('m0.1.0.0.1') !== null));
	});
</script>

<i id="m0.1.0.0.1"></i>
