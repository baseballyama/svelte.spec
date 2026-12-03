<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.0.1.0.2 0');
		return () => console.log('teardown 1.0.1.0.2 0 ' + (document.getElementById('m1.0.1.0.2') !== null));
	});
	$effect.pre(() => {
		console.log('init 1.0.1.0.2 1');
	});
</script>

<i id="m1.0.1.0.2"></i>
