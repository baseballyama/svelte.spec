<script>
	import { getContext, hasContext, onDestroy, setContext } from 'svelte';
	console.log('got 2.0.1.1 0 ' + String(getContext('a')));
	setContext('a', 2);
	onDestroy(() => console.log('teardown 2.0.1.1 2 ' + (document.getElementById('m2.0.1.1') !== null)));
	console.log('had 2.0.1.1 3 ' + hasContext('a'));
</script>

<i id="m2.0.1.1"></i>
