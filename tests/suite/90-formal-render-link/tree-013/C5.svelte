<script>
	import { onDestroy, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.0 0');
	});
	setContext('b', 5);
	onDestroy(() => console.log('teardown 1.0 2 ' + (document.getElementById('m1.0') !== null)));
</script>

<i id="m1.0"></i>
