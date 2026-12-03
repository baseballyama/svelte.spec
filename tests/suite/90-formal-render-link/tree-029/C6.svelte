<script>
	import { onMount } from 'svelte';
	console.log('init 0.0.0.1.2 0');
	onMount(() => {
		console.log('run 0.0.0.1.2 1');
	});
	onMount(() => {
		console.log('run 0.0.0.1.2 2');
		return () => console.log('teardown 0.0.0.1.2 2 ' + (document.getElementById('m0.0.0.1.2') !== null));
	});
</script>

<i id="m0.0.0.1.2"></i>
