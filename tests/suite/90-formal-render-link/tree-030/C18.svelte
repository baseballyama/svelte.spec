<script>
	import { onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 2.0.0.0.0 0 ' + (document.getElementById('m2.0.0.0.0') !== null)));
	$effect.pre(() => {
		console.log('init 2.0.0.0.0 1');
	});
</script>

<i id="m2.0.0.0.0"></i>
