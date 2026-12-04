<script>
	import { onDestroy } from 'svelte';
	import C16 from './C16.svelte';
	onDestroy(() => console.log('teardown 0.1.0.1 0 ' + (document.getElementById('m0.1.0.1') !== null)));
</script>

<i id="m0.1.0.1"></i>
<C16 />
