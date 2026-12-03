<script>
	import { onDestroy } from 'svelte';
	$effect(() => {
		console.log('run 2.0.1.0.0 0');
	});
	$effect.pre(() => {
		console.log('init 2.0.1.0.0 1');
	});
	$effect.pre(() => {
		console.log('init 2.0.1.0.0 2');
	});
	onDestroy(() => console.log('teardown 2.0.1.0.0 3 ' + (document.getElementById('m2.0.1.0.0') !== null)));
	console.log('init 2.0.1.0.0 4');
</script>

<i id="m2.0.1.0.0"></i>
