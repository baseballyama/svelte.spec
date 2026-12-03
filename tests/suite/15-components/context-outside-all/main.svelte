<script>
	import { getAllContexts } from 'svelte';
	let message = $state('');

	function run() {
		getAllContexts();
		message = 'no error';
	}
</script>

<button onclick={run}>run</button>
<output>{message}</output>
