<script>
	import { onDestroy, onMount } from 'svelte';
	onDestroy(() => console.log('teardown 0.2 0 ' + (document.getElementById('m0.2') !== null)));
	console.log('init 0.2 1');
	onMount(() => {
		console.log('run 0.2 2');
		return () => console.log('teardown 0.2 2 ' + (document.getElementById('m0.2') !== null));
	});
</script>

<i id="m0.2"></i>
