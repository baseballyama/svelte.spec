<script>
	import { onDestroy, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 2.1.0.0.1.0 0');
	});
	setContext('b', 1);
	console.log('init 2.1.0.0.1.0 2');
	onDestroy(() => console.log('teardown 2.1.0.0.1.0 3 ' + (document.getElementById('m2.1.0.0.1.0') !== null)));
</script>

<i id="m2.1.0.0.1.0"></i>
