<script>
	import { onDestroy, setContext } from 'svelte';
	console.log('init 2.0.2.1.2 0');
	setContext('c', 4);
	$effect.pre(() => {
		console.log('init 2.0.2.1.2 2');
	});
	onDestroy(() => console.log('teardown 2.0.2.1.2 3 ' + (document.getElementById('m2.0.2.1.2') !== null)));
</script>

<i id="m2.0.2.1.2"></i>
