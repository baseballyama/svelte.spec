<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	import C22 from './C22.svelte';
	setContext('a', 9);
	console.log('had 2.2.1.0 1 ' + hasContext('c'));
	onDestroy(() => console.log('teardown 2.2.1.0 2 ' + (document.getElementById('m2.2.1.0') !== null)));
	onDestroy(() => console.log('teardown 2.2.1.0 3 ' + (document.getElementById('m2.2.1.0') !== null)));
</script>

<i id="m2.2.1.0"></i>
<C22 />
