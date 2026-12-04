<script>
	import { setContext } from 'svelte';
	$effect(() => {
		console.log('run 0 0');
	});
	setContext('c', 6);
	$effect(() => {
		console.log('run 0 2');
		return () => console.log('teardown 0 2 ' + (document.getElementById('m0') !== null));
	});
</script>

<i id="m0"></i>
