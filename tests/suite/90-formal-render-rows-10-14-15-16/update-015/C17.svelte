<script>
	import { onDestroy } from 'svelte';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	$effect(() => {
		console.log('run 0.2.0 0');
	});
	onDestroy(() => console.log('teardown 0.2.0 1 ' + (document.getElementById('m0.2.0') !== null)));
	onDestroy(() => console.log('teardown 0.2.0 2 ' + (document.getElementById('m0.2.0') !== null)));
</script>

<i id="m0.2.0"></i>
<C18 />
<C19 />
