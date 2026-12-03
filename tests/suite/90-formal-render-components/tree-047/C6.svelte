<script>
	import { onDestroy, onMount } from 'svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	onMount(() => {
		console.log('run 0.1.0.1 0');
	});
	console.log('init 0.1.0.1 1');
	onDestroy(() => console.log('teardown 0.1.0.1 2 ' + (document.getElementById('m0.1.0.1') !== null)));
</script>

<i id="m0.1.0.1"></i>
<C7 />
<C8 />
