<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.0.2 0');
		return () => console.log('teardown 2.0.2 0 ' + (document.getElementById('m2.0.2') !== null));
	});
</script>

<i id="m2.0.2"></i>
