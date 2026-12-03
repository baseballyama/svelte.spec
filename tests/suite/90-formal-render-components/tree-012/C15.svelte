<script>
	import { onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 0.1.1 0 ' + (document.getElementById('m0.1.1') !== null)));
	$effect.pre(() => {
		console.log('init 0.1.1 1');
	});
</script>

<i id="m0.1.1"></i>
