<script>
	import { onMount } from 'svelte';
	import C23 from './C23.svelte';
	import C28 from './C28.svelte';
	$effect(() => {
		console.log('run 2 0');
	});
	onMount(() => {
		console.log('run 2 1');
	});
	console.log('init 2 2');
	onMount(() => {
		console.log('run 2 3');
	});
	console.log('init 2 4');
</script>

<i id="m2"></i>
<C23 />
<C28 />
