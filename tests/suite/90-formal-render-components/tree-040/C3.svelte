<script>
	import { onDestroy } from 'svelte';
	$effect(() => {
		console.log('run 0.0.0.0 0');
	});
	$effect.pre(() => {
		console.log('init 0.0.0.0 1');
	});
	onDestroy(() => console.log('teardown 0.0.0.0 2 ' + (document.getElementById('m0.0.0.0') !== null)));
</script>

<i id="m0.0.0.0"></i>
