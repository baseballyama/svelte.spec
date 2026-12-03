<script>
	import { onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.0.2.0.1 0');
	});
	onMount(() => {
		console.log('run 0.0.2.0.1 1');
		return () => console.log('teardown 0.0.2.0.1 1 ' + (document.getElementById('m0.0.2.0.1') !== null));
	});
</script>

<i id="m0.0.2.0.1"></i>
