<script>
	import { getContext, onDestroy } from 'svelte';
	import C23 from './C23.svelte';
	import C27 from './C27.svelte';
	console.log('got 2.0 0 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 2.0 1 ' + (document.getElementById('m2.0') !== null)));
</script>

<i id="m2.0"></i>
<C23 />
<C27 />
