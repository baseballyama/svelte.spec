<script>
	import { onDestroy, setContext } from 'svelte';
	console.log('init 0.0 0');
	setContext('a', 6);
	onDestroy(() => console.log('teardown 0.0 2 ' + (document.getElementById('m0.0') !== null)));
</script>

<i id="m0.0"></i>
