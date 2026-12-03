<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.1.0.0.2 0');
		return () => console.log('teardown 0.1.0.0.2 0 ' + (document.getElementById('m0.1.0.0.2') !== null));
	});
</script>

<i id="m0.1.0.0.2"></i>
