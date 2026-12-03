<script>
	import { getContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.2 0');
	});
	console.log('got 1.2 1 ' + String(getContext('c')));
	console.log('got 1.2 2 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 1.2 3');
	});
	console.log('init 1.2 4');
</script>

<i id="m1.2"></i>
