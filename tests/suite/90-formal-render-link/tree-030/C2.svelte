<script>
	import { onDestroy } from 'svelte';
	$effect(() => {
		console.log('run 0.1 0');
		return () => console.log('teardown 0.1 0 ' + (document.getElementById('m0.1') !== null));
	});
	onDestroy(() => console.log('teardown 0.1 1 ' + (document.getElementById('m0.1') !== null)));
	onDestroy(() => console.log('teardown 0.1 2 ' + (document.getElementById('m0.1') !== null)));
</script>

<i id="m0.1"></i>
