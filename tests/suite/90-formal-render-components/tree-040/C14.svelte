<script>
	import { onDestroy } from 'svelte';
	import C15 from './C15.svelte';
	$effect(() => {
		console.log('run 2.0.1 0');
		return () => console.log('teardown 2.0.1 0 ' + (document.getElementById('m2.0.1') !== null));
	});
	onDestroy(() => console.log('teardown 2.0.1 1 ' + (document.getElementById('m2.0.1') !== null)));
</script>

<i id="m2.0.1"></i>
<C15 />
