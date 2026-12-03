<script>
	import { onDestroy, onMount } from 'svelte';
	onDestroy(() => console.log('teardown 1.0.1.1.2 0 ' + (document.getElementById('m1.0.1.1.2') !== null)));
	onMount(() => {
		console.log('run 1.0.1.1.2 1');
		return () => console.log('teardown 1.0.1.1.2 1 ' + (document.getElementById('m1.0.1.1.2') !== null));
	});
</script>

<i id="m1.0.1.1.2"></i>
