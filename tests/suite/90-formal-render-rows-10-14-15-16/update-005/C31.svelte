<script>
	import { hasContext, onMount, setContext } from 'svelte';
	setContext('c', 4);
	$effect.pre(() => {
		console.log('init 2.1.1.2.1.1 1');
	});
	onMount(() => {
		console.log('run 2.1.1.2.1.1 2');
	});
	console.log('had 2.1.1.2.1.1 3 ' + hasContext('b'));
	$effect.pre(() => {
		console.log('init 2.1.1.2.1.1 4');
	});
	onMount(() => {
		console.log('run 2.1.1.2.1.1 5');
		return () => console.log('teardown 2.1.1.2.1.1 5 ' + (document.getElementById('m2.1.1.2.1.1') !== null));
	});
</script>

<i id="m2.1.1.2.1.1"></i>
