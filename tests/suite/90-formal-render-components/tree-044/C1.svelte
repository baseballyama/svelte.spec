<script>
	import { hasContext, onDestroy } from 'svelte';
	import C2 from './C2.svelte';
	onDestroy(() => console.log('teardown 0 0 ' + (document.getElementById('m0') !== null)));
	console.log('had 0 1 ' + hasContext('b'));
</script>

<i id="m0"></i>
<C2 />
