<script>
	import { onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 2.2.1.0.0 0');
	});
	onMount(() => {
		console.log('run 2.2.1.0.0 1');
		return () => console.log('teardown 2.2.1.0.0 1 ' + (document.getElementById('m2.2.1.0.0') !== null));
	});
	onMount(() => {
		console.log('run 2.2.1.0.0 2');
	});
	$effect(() => {
		console.log('run 2.2.1.0.0 3');
		return () => console.log('teardown 2.2.1.0.0 3 ' + (document.getElementById('m2.2.1.0.0') !== null));
	});
</script>

<i id="m2.2.1.0.0"></i>
