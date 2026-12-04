<script>
	import { setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.2 0');
	});
	setContext('c', 3);
	$effect(() => {
		console.log('run 0.2 2');
		return () => console.log('teardown 0.2 2 ' + (document.getElementById('m0.2') !== null));
	});
	$effect(() => {
		console.log('run 0.2 3');
		return () => console.log('teardown 0.2 3 ' + (document.getElementById('m0.2') !== null));
	});
</script>

<i id="m0.2"></i>
