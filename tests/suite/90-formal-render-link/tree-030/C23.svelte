<script>
	import { onDestroy } from 'svelte';
	$effect.pre(() => {
		console.log('init 2.0.0.1.0.2 0');
	});
	$effect.pre(() => {
		console.log('init 2.0.0.1.0.2 1');
	});
	onDestroy(() => console.log('teardown 2.0.0.1.0.2 2 ' + (document.getElementById('m2.0.0.1.0.2') !== null)));
	$effect(() => {
		console.log('run 2.0.0.1.0.2 3');
		return () => console.log('teardown 2.0.0.1.0.2 3 ' + (document.getElementById('m2.0.0.1.0.2') !== null));
	});
</script>

<i id="m2.0.0.1.0.2"></i>
