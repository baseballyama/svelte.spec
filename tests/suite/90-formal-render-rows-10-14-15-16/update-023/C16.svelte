<script>
	import { hasContext, onMount, setContext } from 'svelte';
	console.log('had 2.0.0.1.0.1 0 ' + hasContext('b'));
	setContext('a', 6);
	console.log('init 2.0.0.1.0.1 2');
	$effect.pre(() => {
		console.log('init 2.0.0.1.0.1 3');
	});
	onMount(() => {
		console.log('run 2.0.0.1.0.1 4');
		return () => console.log('teardown 2.0.0.1.0.1 4 ' + (document.getElementById('m2.0.0.1.0.1') !== null));
	});
</script>

<i id="m2.0.0.1.0.1"></i>
