<script>
	import { onDestroy, onMount } from 'svelte';
	console.log('init 2.1.1.0.0.0 0');
	onDestroy(() => console.log('teardown 2.1.1.0.0.0 1 ' + (document.getElementById('m2.1.1.0.0.0') !== null)));
	onMount(() => {
		console.log('run 2.1.1.0.0.0 2');
		return () => console.log('teardown 2.1.1.0.0.0 2 ' + (document.getElementById('m2.1.1.0.0.0') !== null));
	});
</script>

<i id="m2.1.1.0.0.0"></i>
