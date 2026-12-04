<script>
	import { onDestroy, onMount } from 'svelte';
	console.log('init 1.0 0');
	onMount(() => {
		console.log('run 1.0 1');
		return () => console.log('teardown 1.0 1 ' + (document.getElementById('m1.0') !== null));
	});
	onDestroy(() => console.log('teardown 1.0 2 ' + (document.getElementById('m1.0') !== null)));
	$effect.pre(() => {
		console.log('init 1.0 3');
	});
</script>

<i id="m1.0"></i>
