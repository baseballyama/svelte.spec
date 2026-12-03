<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	console.log('had 0.0.1.1.1.0 0 ' + hasContext('b'));
	setContext('c', 8);
	$effect.pre(() => {
		console.log('init 0.0.1.1.1.0 2');
	});
	onDestroy(() => console.log('teardown 0.0.1.1.1.0 3 ' + (document.getElementById('m0.0.1.1.1.0') !== null)));
</script>

<i id="m0.0.1.1.1.0"></i>
