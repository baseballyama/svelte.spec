<script>
	import { onDestroy } from 'svelte';
	import C41 from './C41.svelte';
	import C42 from './C42.svelte';
	onDestroy(() => console.log('teardown 2.1.0 0 ' + (document.getElementById('m2.1.0') !== null)));
</script>

<i id="m2.1.0"></i>
<C41 />
<C42 />
