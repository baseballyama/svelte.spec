<script>
	import { onDestroy } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.0.0.0 0');
	});
	onDestroy(() => console.log('teardown 0.0.0.0 1 ' + (document.getElementById('m0.0.0.0') !== null)));
</script>

<i id="m0.0.0.0"></i>
