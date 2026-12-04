<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.2.1.0.0 0');
		return () => console.log('teardown 1.2.1.0.0 0 ' + (document.getElementById('m1.2.1.0.0') !== null));
	});
</script>

<i id="m1.2.1.0.0"></i>
