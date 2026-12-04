<script>
	import { getContext, onMount, setContext } from 'svelte';
	setContext('c', 7);
	setContext('c', 9);
	console.log('init 1.0.1.1 2');
	console.log('got 1.0.1.1 3 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1.0.1.1 4');
	});
</script>

<i id="m1.0.1.1"></i>
