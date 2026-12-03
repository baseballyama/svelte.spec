<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.0.1.2.0 0');
		return () => console.log('teardown 1.0.1.2.0 0 ' + (document.getElementById('m1.0.1.2.0') !== null));
	});
	onMount(() => {
		console.log('run 1.0.1.2.0 1');
	});
</script>

<i id="m1.0.1.2.0"></i>
