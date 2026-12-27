<script>
	import { called, fail } from './lib.js';
</script>

<svelte:boundary>{fail('a')}{#snippet failed(v251, v252)}<i>no {v251} {called(v252)}</i>{/snippet}</svelte:boundary>
