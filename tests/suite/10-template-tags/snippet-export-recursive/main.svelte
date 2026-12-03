<script>
	import { one, countdown } from './Lib.svelte';
</script>

<p>{@render one()}</p>
<p>{@render countdown(2)}</p>
