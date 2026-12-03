<script>
	import { getContext, setContext } from 'svelte';
	setContext('k', 'value');
	let message = $state('');
	const before = getContext('k');

	async function later() {
		await Promise.resolve();
		getContext('k');
		message = 'no error';
	}

	// not awaited and not caught: the rejection is unhandled
	later();
</script>

<p>{before}</p>
<output>{message}</output>
