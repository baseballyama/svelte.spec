<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('a', 8);
	onDestroy(() => console.log('teardown 1.2 1 ' + (document.getElementById('m1.2') !== null)));
	$effect(() => {
		console.log('run 1.2 2');
		return () => console.log('teardown 1.2 2 ' + (document.getElementById('m1.2') !== null));
	});
	$effect(() => {
		console.log('run 1.2 3');
		return () => console.log('teardown 1.2 3 ' + (document.getElementById('m1.2') !== null));
	});
	onDestroy(() => console.log('teardown 1.2 4 ' + (document.getElementById('m1.2') !== null)));
</script>

<i id="m1.2"></i>
