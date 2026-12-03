<script>
	import { setContext } from 'svelte';
	let run = $state(false);
	let message = $state('');

	$effect(() => {
		if (run) {
			setContext('k', 1);
			message = 'no error';
		}
	});
</script>

<button onclick={() => (run = true)}>run</button>
<output>{message}</output>
