<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.2.0.1 0');
	});
	$effect(() => {
		console.log('run 2.2.0.1 1');
		return () => console.log('teardown 2.2.0.1 1 ' + (document.getElementById('m2.2.0.1') !== null));
	});
</script>

<i id="m2.2.0.1"></i>
