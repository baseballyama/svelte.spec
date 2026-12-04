<script>
	import { getContext, hasContext, onDestroy, setContext } from 'svelte';
	console.log('got 0.0.0.0.1.1 0 ' + String(getContext('c')));
	console.log('had 0.0.0.0.1.1 1 ' + hasContext('b'));
	setContext('c', 6);
	console.log('got 0.0.0.0.1.1 3 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 0.0.0.0.1.1 4 ' + (document.getElementById('m0.0.0.0.1.1') !== null)));
	onDestroy(() => console.log('teardown 0.0.0.0.1.1 5 ' + (document.getElementById('m0.0.0.0.1.1') !== null)));
</script>

<i id="m0.0.0.0.1.1"></i>
