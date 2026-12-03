<script>
	import { setContext } from 'svelte';
	let message = $state('');

	function run() {
		setContext('k', 1);
		message = 'no error';
	}
</script>

<button onclick={run}>run</button>
<output>{message}</output>
