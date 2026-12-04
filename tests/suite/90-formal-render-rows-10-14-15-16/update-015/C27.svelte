<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.0.1.0.1 0');
		return () => console.log('teardown 1.0.1.0.1 0 ' + (document.getElementById('m1.0.1.0.1') !== null));
	});
</script>

<i id="m1.0.1.0.1"></i>
