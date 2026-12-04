<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	import C9 from './C9.svelte';
	console.log('got 0.0.0.2 0 ' + String(getContext('a')));
	setContext('b', 1);
	setContext('c', 1);
	onDestroy(() => console.log('teardown 0.0.0.2 3 ' + (document.getElementById('m0.0.0.2') !== null)));
	onDestroy(() => console.log('teardown 0.0.0.2 4 ' + (document.getElementById('m0.0.0.2') !== null)));
</script>

<i id="m0.0.0.2"></i>
<C9 />
