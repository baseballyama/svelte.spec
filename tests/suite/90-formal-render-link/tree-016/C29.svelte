<script>
	import { getContext, onMount, setContext } from 'svelte';
	setContext('c', 9);
	onMount(() => {
		console.log('run 2.1.1.1 1');
	});
	console.log('got 2.1.1.1 2 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 2.1.1.1 3');
		return () => console.log('teardown 2.1.1.1 3 ' + (document.getElementById('m2.1.1.1') !== null));
	});
	onMount(() => {
		console.log('run 2.1.1.1 4');
		return () => console.log('teardown 2.1.1.1 4 ' + (document.getElementById('m2.1.1.1') !== null));
	});
</script>

<i id="m2.1.1.1"></i>
