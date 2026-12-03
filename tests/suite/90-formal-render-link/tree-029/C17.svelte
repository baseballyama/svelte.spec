<script>
	import { onDestroy } from 'svelte';
	$effect(() => {
		console.log('run 1.0.0.0.1.0 0');
	});
	onDestroy(() => console.log('teardown 1.0.0.0.1.0 1 ' + (document.getElementById('m1.0.0.0.1.0') !== null)));
</script>

<i id="m1.0.0.0.1.0"></i>
