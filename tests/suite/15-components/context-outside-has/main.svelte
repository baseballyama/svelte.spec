<script>
	import { hasContext } from 'svelte';
	let message = $state('');

	function run() {
		hasContext('k');
		message = 'no error';
	}
</script>

<button onclick={run}>run</button>
<output>{message}</output>
