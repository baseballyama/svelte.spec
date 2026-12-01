<script>
	import { add, plus } from './Lib.svelte';
	let n = $state(1);
</script>

<button onclick={() => n++}>inc</button>
{@render add(n, 2)}
{@render plus(3, 4)}
