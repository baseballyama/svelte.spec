<script>
	import { onDestroy } from 'svelte';
	$effect(() => {
		console.log('run 2.1.0.2 0');
		return () => console.log('teardown 2.1.0.2 0 ' + (document.getElementById('m2.1.0.2') !== null));
	});
	onDestroy(() => console.log('teardown 2.1.0.2 1 ' + (document.getElementById('m2.1.0.2') !== null)));
</script>

<i id="m2.1.0.2"></i>
