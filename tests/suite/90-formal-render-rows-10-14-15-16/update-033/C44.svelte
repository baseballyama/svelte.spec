<script>
	import { onDestroy } from 'svelte';
	console.log('init 1.1.1.1.0 0');
	onDestroy(() => console.log('teardown 1.1.1.1.0 1 ' + (document.getElementById('m1.1.1.1.0') !== null)));
</script>

<i id="m1.1.1.1.0"></i>
