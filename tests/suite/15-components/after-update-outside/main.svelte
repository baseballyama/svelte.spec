<script>
	import { afterUpdate } from 'svelte';
	let message = '';

	function run() {
		afterUpdate(() => {});
		message = 'no error';
	}
</script>

<button on:click={run}>run</button>
<output>{message}</output>
