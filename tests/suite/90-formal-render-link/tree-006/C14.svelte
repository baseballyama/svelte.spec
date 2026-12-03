<script>
	import { getContext, hasContext, onDestroy, setContext } from 'svelte';
	import C15 from './C15.svelte';
	console.log('got 1.0 0 ' + String(getContext('a')));
	console.log('had 1.0 1 ' + hasContext('a'));
	setContext('c', 5);
	onDestroy(() => console.log('teardown 1.0 3 ' + (document.getElementById('m1.0') !== null)));
	onDestroy(() => console.log('teardown 1.0 4 ' + (document.getElementById('m1.0') !== null)));
</script>

<i id="m1.0"></i>
<C15 />
