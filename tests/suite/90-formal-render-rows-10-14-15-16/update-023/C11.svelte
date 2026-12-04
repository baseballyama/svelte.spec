<script>
	import { getContext, onMount, setContext } from 'svelte';
	console.log('got 2.0.0.0.0 0 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 2.0.0.0.0 1');
	});
	setContext('a', 8);
	console.log('got 2.0.0.0.0 3 ' + String(getContext('a')));
	setContext('a', 2);
</script>

<i id="m2.0.0.0.0"></i>
