<script>
	import { onDestroy } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.0.0.0 0');
	});
	console.log('init 1.0.0.0 1');
	onDestroy(() => console.log('teardown 1.0.0.0 2 ' + (document.getElementById('m1.0.0.0') !== null)));
</script>

<i id="m1.0.0.0"></i>
