<script>
	import { onMount } from 'svelte';
	$effect(() => {
		console.log('run 0.1.0.2.1.1 0');
		return () => console.log('teardown 0.1.0.2.1.1 0 ' + (document.getElementById('m0.1.0.2.1.1') !== null));
	});
	onMount(() => {
		console.log('run 0.1.0.2.1.1 1');
		return () => console.log('teardown 0.1.0.2.1.1 1 ' + (document.getElementById('m0.1.0.2.1.1') !== null));
	});
</script>

<i id="m0.1.0.2.1.1"></i>
