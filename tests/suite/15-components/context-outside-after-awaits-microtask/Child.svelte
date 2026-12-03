<script>
	import { getContext, hasContext } from 'svelte';
	const first = await Promise.resolve('one');
	const value = getContext('key');

	// runs after the initialization of this instance has finished, outside any component
	const probe = new Promise((resolve) => {
		queueMicrotask(() => {
			try {
				hasContext('key');
				resolve('no error');
			} catch {
				resolve('threw');
			}
		});
	});
</script>

<p>{first} {value} {await probe}</p>
