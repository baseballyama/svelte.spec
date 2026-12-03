<script>
	import { beforeUpdate } from 'svelte';
	let message = '';

	function run() {
		beforeUpdate(() => {});
		message = 'no error';
	}
</script>

<button on:click={run}>run</button>
<output>{message}</output>
