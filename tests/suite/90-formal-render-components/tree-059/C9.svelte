<script>
	import { onDestroy, onMount } from 'svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	onMount(() => {
		console.log('run 0.0.2 0');
		return () => console.log('teardown 0.0.2 0 ' + (document.getElementById('m0.0.2') !== null));
	});
	onDestroy(() => console.log('teardown 0.0.2 1 ' + (document.getElementById('m0.0.2') !== null)));
</script>

<i id="m0.0.2"></i>
<C10 />
<C11 />
