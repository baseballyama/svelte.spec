<script>
	import { onDestroy } from 'svelte';
	import C37 from './C37.svelte';
	import C38 from './C38.svelte';
	$effect(() => {
		console.log('run 2.0 0');
	});
	onDestroy(() => console.log('teardown 2.0 1 ' + (document.getElementById('m2.0') !== null)));
	onDestroy(() => console.log('teardown 2.0 2 ' + (document.getElementById('m2.0') !== null)));
</script>

<i id="m2.0"></i>
<C37 />
<C38 />
