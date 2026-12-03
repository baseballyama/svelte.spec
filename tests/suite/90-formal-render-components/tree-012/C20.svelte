<script>
	import { onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.0.1.0 0');
	});
	$effect.pre(() => {
		console.log('init 1.0.1.0 1');
	});
	console.log('init 1.0.1.0 2');
	onMount(() => {
		console.log('run 1.0.1.0 3');
		return () => console.log('teardown 1.0.1.0 3 ' + (document.getElementById('m1.0.1.0') !== null));
	});
</script>

<i id="m1.0.1.0"></i>
