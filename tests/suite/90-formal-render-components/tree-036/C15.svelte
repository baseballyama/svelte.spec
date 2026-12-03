<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('a', 3);
	console.log('init 2.0.0.0.2 1');
	onDestroy(() => console.log('teardown 2.0.0.0.2 2 ' + (document.getElementById('m2.0.0.0.2') !== null)));
</script>

<i id="m2.0.0.0.2"></i>
