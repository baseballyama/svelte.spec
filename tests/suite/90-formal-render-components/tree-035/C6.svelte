<script>
	import { hasContext, onMount, setContext } from 'svelte';
	console.log('init 0.0.0.2 0');
	console.log('had 0.0.0.2 1 ' + hasContext('a'));
	console.log('had 0.0.0.2 2 ' + hasContext('b'));
	setContext('a', 8);
	$effect.pre(() => {
		console.log('init 0.0.0.2 4');
	});
	onMount(() => {
		console.log('run 0.0.0.2 5');
		return () => console.log('teardown 0.0.0.2 5 ' + (document.getElementById('m0.0.0.2') !== null));
	});
</script>

<i id="m0.0.0.2"></i>
