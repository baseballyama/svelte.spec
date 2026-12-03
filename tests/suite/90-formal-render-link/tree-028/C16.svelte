<script>
	import { getContext, hasContext, onDestroy, setContext } from 'svelte';
	console.log('got 1.1.1.1 0 ' + String(getContext('a')));
	setContext('b', 3);
	console.log('had 1.1.1.1 2 ' + hasContext('c'));
	onDestroy(() => console.log('teardown 1.1.1.1 3 ' + (document.getElementById('m1.1.1.1') !== null)));
</script>

<i id="m1.1.1.1"></i>
