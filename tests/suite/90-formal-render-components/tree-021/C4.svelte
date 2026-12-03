<script>
	import { onMount } from 'svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	onMount(() => {
		console.log('run 2.0.0 0');
	});
	onMount(() => {
		console.log('run 2.0.0 1');
	});
</script>

<i id="m2.0.0"></i>
<C5 />
<C6 />
