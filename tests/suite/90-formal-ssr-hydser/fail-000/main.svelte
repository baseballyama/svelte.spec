<script>
	import { hydratable } from 'svelte';
	const value = hydratable('v', () => (new Set([{ "a": 123456789012345678901234567890n, "b": "\u003c!--", "x_y": 1 }, new Set([-1.5]), Promise.reject(new Error("r"))])));
</script>

<p>x</p>
