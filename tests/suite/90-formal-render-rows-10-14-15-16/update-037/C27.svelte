<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.2.1.0.0.2 0');
		return () => console.log('teardown 1.2.1.0.0.2 0 ' + (document.getElementById('m1.2.1.0.0.2') !== null));
	});
	onMount(() => {
		console.log('run 1.2.1.0.0.2 1');
		return () => console.log('teardown 1.2.1.0.0.2 1 ' + (document.getElementById('m1.2.1.0.0.2') !== null));
	});
</script>

<i id="m1.2.1.0.0.2"></i>
