<script lang="ts">
	import { count } from './count.js';
	let x: typeof $count = 1;
	function f<T extends typeof $count>(y: T): T {
		return y;
	}
</script>

<p>{f<typeof $count>(x as typeof $count)}</p>
