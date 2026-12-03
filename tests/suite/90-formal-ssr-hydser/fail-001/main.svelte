<script>
	import { hydratable } from 'svelte';
	const value = hydratable('v', () => ([new Set([Promise.resolve({  }), [new Map([])], [Promise.resolve(new (class K {})())]]), Promise.resolve(new URL("https://example.com/a?b=1#c"))]));
</script>

<p>x</p>
