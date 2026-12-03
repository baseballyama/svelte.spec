<script>
	import { onDestroy } from 'svelte';
	console.log('init 1.1.1.1 0');
	$effect.pre(() => {
		console.log('init 1.1.1.1 1');
	});
	onDestroy(() => console.log('teardown 1.1.1.1 2 ' + (document.getElementById('m1.1.1.1') !== null)));
</script>

<i id="m1.1.1.1"></i>
