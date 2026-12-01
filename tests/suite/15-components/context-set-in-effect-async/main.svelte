<script>
	import { setContext } from 'svelte';
	let run = $state(false);
	let message = $state('');

	$effect(() => {
		if (run) {
			try {
				setContext('k', 1);
				message = 'no error';
			} catch (e) {
				message = e.message.includes('set_context_after_init') ? 'set_context_after_init' : e.message;
			}
		}
	});
</script>

<button onclick={() => (run = true)}>run</button>
<output>{message}</output>
