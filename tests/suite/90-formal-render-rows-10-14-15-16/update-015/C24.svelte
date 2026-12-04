<script>
	import { onDestroy, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 1.0.0.0.2 0 ' + (document.getElementById('m1.0.0.0.2') !== null)));
	setContext('c', 2);
	onDestroy(() => console.log('teardown 1.0.0.0.2 2 ' + (document.getElementById('m1.0.0.0.2') !== null)));
</script>

<i id="m1.0.0.0.2"></i>
