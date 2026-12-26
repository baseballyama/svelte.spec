<script lang="ts">
	import { count } from './count.js';
	let x: typeof $count = 1;
</script>

<p>{x}{($count as typeof $count)!}</p>
