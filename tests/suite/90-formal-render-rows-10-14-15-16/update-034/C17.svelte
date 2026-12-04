<script>
	import { onMount } from 'svelte';
	$effect(() => {
		console.log('run 2.2.1.1.0.2 0');
	});
	$effect.pre(() => {
		console.log('init 2.2.1.1.0.2 1');
	});
	onMount(() => {
		console.log('run 2.2.1.1.0.2 2');
		return () => console.log('teardown 2.2.1.1.0.2 2 ' + (document.getElementById('m2.2.1.1.0.2') !== null));
	});
</script>

<i id="m2.2.1.1.0.2"></i>
