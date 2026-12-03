<script>
	import { onMount, setContext } from 'svelte';
	setContext('b', 2);
	onMount(() => {
		console.log('run 2.1.1.0.1.0 1');
	});
	setContext('a', 1);
	onMount(() => {
		console.log('run 2.1.1.0.1.0 3');
		return () => console.log('teardown 2.1.1.0.1.0 3 ' + (document.getElementById('m2.1.1.0.1.0') !== null));
	});
	onMount(() => {
		console.log('run 2.1.1.0.1.0 4');
		return () => console.log('teardown 2.1.1.0.1.0 4 ' + (document.getElementById('m2.1.1.0.1.0') !== null));
	});
</script>

<i id="m2.1.1.0.1.0"></i>
