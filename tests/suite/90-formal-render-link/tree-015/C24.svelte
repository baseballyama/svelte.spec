<script>
	import { onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.1.0.0 0');
	});
	onMount(() => {
		console.log('run 1.1.0.0 1');
	});
	onMount(() => {
		console.log('run 1.1.0.0 2');
		return () => console.log('teardown 1.1.0.0 2 ' + (document.getElementById('m1.1.0.0') !== null));
	});
</script>

<i id="m1.1.0.0"></i>
