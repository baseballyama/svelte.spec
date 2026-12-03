<script>
	import { getContext } from 'svelte';
	let message = $state('');

	function run() {
		getContext('k');
		message = 'no error';
	}
</script>

<button onclick={run}>run</button>
<output>{message}</output>
