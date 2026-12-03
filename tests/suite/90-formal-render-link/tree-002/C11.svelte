<script>
	import { onDestroy, onMount } from 'svelte';
	onDestroy(() => console.log('teardown 1.1 0 ' + (document.getElementById('m1.1') !== null)));
	onMount(() => {
		console.log('run 1.1 1');
		return () => console.log('teardown 1.1 1 ' + (document.getElementById('m1.1') !== null));
	});
	$effect(() => {
		console.log('run 1.1 2');
		return () => console.log('teardown 1.1 2 ' + (document.getElementById('m1.1') !== null));
	});
</script>

<i id="m1.1"></i>
