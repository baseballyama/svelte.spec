<script>
	import { hydratable } from 'svelte';
	const value = hydratable('v', () => (Promise.resolve(new Set([{ "$d": new (class K {})(), "x_y": (() => 1) }, [123456789012345678901234567890n], new RegExp("x", "gimsuy")]))));
</script>

<p>x</p>
