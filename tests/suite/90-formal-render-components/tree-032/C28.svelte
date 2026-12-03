<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.0.0.0.0 0');
		return () => console.log('teardown 2.0.0.0.0 0 ' + (document.getElementById('m2.0.0.0.0') !== null));
	});
</script>

<i id="m2.0.0.0.0"></i>
