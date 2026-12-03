<script>
	import { hasContext, onMount } from 'svelte';
	$effect(() => {
		console.log('run 0.0 0');
		return () => console.log('teardown 0.0 0 ' + (document.getElementById('m0.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0 1');
	});
	$effect.pre(() => {
		console.log('init 0.0 2');
	});
	console.log('had 0.0 3 ' + hasContext('b'));
	$effect.pre(() => {
		console.log('init 0.0 4');
	});
</script>

<i id="m0.0"></i>
