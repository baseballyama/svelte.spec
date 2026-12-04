<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.2.1.1.0.0 0');
		return () => console.log('teardown 2.2.1.1.0.0 0 ' + (document.getElementById('m2.2.1.1.0.0') !== null));
	});
</script>

<i id="m2.2.1.1.0.0"></i>
