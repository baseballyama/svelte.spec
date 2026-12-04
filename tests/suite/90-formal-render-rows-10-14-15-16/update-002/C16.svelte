<script>
	import { onDestroy } from 'svelte';
	import C17 from './C17.svelte';
	onDestroy(() => console.log('teardown 2.0.0.1 0 ' + (document.getElementById('m2.0.0.1') !== null)));
</script>

<i id="m2.0.0.1"></i>
<C17 />
