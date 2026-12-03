<script>
	import { onDestroy } from 'svelte';
	let message = $state('');

	function run() {
		onDestroy(() => {});
		message = 'no error';
	}
</script>

<button onclick={run}>run</button>
<output>{message}</output>
