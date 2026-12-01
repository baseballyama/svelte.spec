<script>
	import { afterUpdate } from 'svelte';
	let message = '';

	function run() {
		try {
			afterUpdate(() => {});
			message = 'no error';
		} catch (e) {
			message = e.message.includes('lifecycle_outside_component') ? 'lifecycle_outside_component' : e.message;
		}
	}
</script>

<button on:click={run}>run</button>
<output>{message}</output>
