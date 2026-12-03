<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.0.2.0.1 0');
	});
	console.log('had 1.0.2.0.1 1 ' + hasContext('b'));
	setContext('a', 8);
	setContext('c', 5);
	onDestroy(() => console.log('teardown 1.0.2.0.1 4 ' + (document.getElementById('m1.0.2.0.1') !== null)));
</script>

<i id="m1.0.2.0.1"></i>
