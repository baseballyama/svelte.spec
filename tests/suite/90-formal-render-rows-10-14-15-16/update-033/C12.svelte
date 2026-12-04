<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('c', 3);
	setContext('b', 3);
	$effect.pre(() => {
		console.log('init 0.0.1.2.0.0 2');
	});
	onDestroy(() => console.log('teardown 0.0.1.2.0.0 3 ' + (document.getElementById('m0.0.1.2.0.0') !== null)));
</script>

<i id="m0.0.1.2.0.0"></i>
