<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('c', 1);
	console.log('init 0.0.0.0.0.0 1');
	onDestroy(() => console.log('teardown 0.0.0.0.0.0 2 ' + (document.getElementById('m0.0.0.0.0.0') !== null)));
</script>

<i id="m0.0.0.0.0.0"></i>
