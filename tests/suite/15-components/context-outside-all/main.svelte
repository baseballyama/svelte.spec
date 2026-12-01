<script>
	import { getAllContexts } from 'svelte';
	let message = $state('');

	function run() {
		try {
			getAllContexts();
			message = 'no error';
		} catch (e) {
			message = e.message.includes('lifecycle_outside_component') ? 'lifecycle_outside_component' : e.message;
		}
	}
</script>

<button onclick={run}>run</button>
<output>{message}</output>
