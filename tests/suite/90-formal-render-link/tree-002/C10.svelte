<script>
	import { onDestroy } from 'svelte';
	$effect(() => {
		console.log('run 1.0.0.1.1 0');
		return () => console.log('teardown 1.0.0.1.1 0 ' + (document.getElementById('m1.0.0.1.1') !== null));
	});
	$effect(() => {
		console.log('run 1.0.0.1.1 1');
	});
	onDestroy(() => console.log('teardown 1.0.0.1.1 2 ' + (document.getElementById('m1.0.0.1.1') !== null)));
</script>

<i id="m1.0.0.1.1"></i>
