<script>
	import { onMount } from 'svelte';
	let message = $state('');

	function run() {
		onMount(() => {});
		message = 'no error';
	}
</script>

<button onclick={run}>run</button>
<output>{message}</output>
