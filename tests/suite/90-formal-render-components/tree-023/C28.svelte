<script>
	import { onDestroy } from 'svelte';
	$effect(() => {
		console.log('run 2.0.2.1.0 0');
	});
	onDestroy(() => console.log('teardown 2.0.2.1.0 1 ' + (document.getElementById('m2.0.2.1.0') !== null)));
</script>

<i id="m2.0.2.1.0"></i>
