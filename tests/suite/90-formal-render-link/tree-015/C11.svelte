<script>
	import { hasContext, onDestroy } from 'svelte';
	import C12 from './C12.svelte';
	console.log('had 0.2 0 ' + hasContext('c'));
	onDestroy(() => console.log('teardown 0.2 1 ' + (document.getElementById('m0.2') !== null)));
</script>

<i id="m0.2"></i>
<C12 />
